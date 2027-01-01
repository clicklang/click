//! Select before lowering nominal Rust receivers to their logical values.
//! A structure contributes its immediate children. A consuming operation
//! contributes only its own contract name. Keep the DAG shared until the
//! parsed contracts are available, including when all guards are empty.

use super::super::program_predicates::{ProductReceiver, Selection, Variant};
use super::super::rust_reference_authority::DeclaredRustType;
use super::*;

enum Step {
    Visit(String, bool),
    Finish(String, Selection),
}

impl Operations<'_> {
    pub(super) fn select(
        &mut self,
        ty: &str,
        position: &SourcePosition,
        edges: &mut BTreeSet<String>,
    ) -> Result<String, ClickError> {
        let Some(carrier) = self.ownership.product_type(ty) else {
            return self.select_representation(ty, false, position, edges);
        };
        // Select the operation at the nominal type. Only the parsed
        // operand can tell us whether it is a place or a constructor.
        let id = self.select_representation(ty, true, position, edges)?;
        if !self.selections.products.contains_key(&id) {
            let place = match &self.selections.nodes[&id] {
                Selection::Product { contract, .. } => Some(contract.clone()),
                _ if self.destructors.records.contains_key(ty) => None,
                _ => Some(self.select_representation(ty, false, position, edges)?),
            };
            self.selections
                .products
                .insert(id.clone(), ProductReceiver { carrier, place });
        }
        Ok(id)
    }

    fn select_representation(
        &mut self,
        ty: &str,
        embedded: bool,
        position: &SourcePosition,
        edges: &mut BTreeSet<String>,
    ) -> Result<String, ClickError> {
        let member = self.member.name();
        // '#' cannot occur in a written identifier. The key is local to
        // this module and never crosses the declaration expansion boundary.
        let key =
            |ty: &str, embedded| format!("{member}#{}{ty}", if embedded { "value#" } else { "" });
        let mut pending = vec![Step::Visit(ty.into(), embedded)];
        let mut active = BTreeSet::new();
        while let Some(step) = pending.pop() {
            work(1);
            let (ty, embedded) = match step {
                Step::Finish(id, selected) => {
                    let mut direct = BTreeSet::new();
                    let mut trivial = true;
                    for child in selected.children() {
                        work(1);
                        trivial &= matches!(self.selections.nodes[child], Selection::Trivial);
                        direct.extend(self.direct[child].iter().cloned());
                    }
                    if let Selection::Contract { operation, .. } = &selected {
                        self.requested.push(operation.clone());
                        direct.insert(operation.clone());
                        trivial = false;
                    }
                    trivial &= !matches!(selected, Selection::Parameter(_));
                    active.remove(&id);
                    self.direct.insert(id.clone(), direct);
                    self.selections.nodes.insert(
                        id,
                        if trivial {
                            Selection::Trivial
                        } else {
                            selected
                        },
                    );
                    continue;
                }
                Step::Visit(ty, embedded) => (ty, embedded),
            };
            let id = key(&ty, embedded);
            if self.selections.nodes.contains_key(&id) {
                continue;
            }
            if !active.insert(id.clone()) {
                return Err(error_at(
                    position,
                    format!("recursive {member} precondition"),
                ));
            }
            let mut children = vec![];
            let mut child = |ty: String, embedded| {
                let id = key(&ty, embedded);
                children.push(Step::Visit(ty, embedded));
                id
            };
            let record = self.destructors.records.get(&ty);
            let method = self.methods.get(&ty);
            let selected = if embedded && record.is_some() && method.is_some() {
                // The same operation applies to a place and to an inline
                // value. Retain the constructor's order, which need not
                // agree with the record's physical layout.
                let Some(ValueShape::Enum { declaration, .. }) = self.ownership.shape(&ty, true)
                else {
                    return Err(missing(position, &ty));
                };
                let [variant] = declaration.variants.as_slice() else {
                    return Err(error_at(position, "expected a record product"));
                };
                work(variant.fields.len());
                Selection::Product {
                    contract: child(ty, false),
                    datatype: declaration
                        .generic
                        .as_ref()
                        .unwrap_or(&declaration.name)
                        .clone(),
                    variant: variant.name.clone(),
                    fields: if variant.field_names.is_empty() {
                        (0..variant.fields.len()).map(|i| i.to_string()).collect()
                    } else {
                        variant.field_names.clone()
                    },
                }
            } else if let Some(method) = method {
                let resource = match self.ownership.transfer(&ty) {
                    Some(super::super::rust_type_resources::Transfer::Declared(name)) => name,
                    _ => ty.clone(),
                };
                Selection::Contract {
                    operation: method.name.clone(),
                    receiver: method.receiver.clone(),
                    resource,
                }
            } else if record.is_some_and(|target| !embedded || target.has_method()) {
                // A product and its addressable record have the same user
                // method. Projecting its fields cannot skip that method.
                return Err(error_at(position, missing_consuming_contract(&ty)));
            } else {
                match self.ownership.shape(&ty, embedded) {
                    Some(ValueShape::Trivial) => Selection::Trivial,
                    Some(ValueShape::Parameter) => Selection::Parameter(ty),
                    Some(ValueShape::Enum { declaration, .. }) => {
                        if declaration.has_drop {
                            return Err(missing(position, &ty));
                        }
                        Selection::Cases {
                            datatype: declaration
                                .generic
                                .as_ref()
                                .unwrap_or(&declaration.name)
                                .clone(),
                            variants: declaration
                                .variants
                                .iter()
                                .map(|variant| {
                                    work(1 + variant.fields.len());
                                    Variant {
                                        name: variant.name.clone(),
                                        fields: variant
                                            .fields
                                            .iter()
                                            .map(|field| {
                                                field.resource_type_name().map(|ty| child(ty, true))
                                            })
                                            .collect(),
                                    }
                                })
                                .collect(),
                        }
                    }
                    Some(ValueShape::Record(layout)) => Selection::Fields {
                        record: ty,
                        fields: layout
                            .fields_in_order()
                            .into_iter()
                            .filter_map(|(field, layout)| {
                                Some((field.to_owned(), child(layout.rust_type()?.into(), false)))
                            })
                            .collect(),
                    },
                    Some(ValueShape::Declared(resource)) => {
                        let declared = DeclaredRustType::of_instance(&resource);
                        let Some(Some(cell)) = declared.owned_cell() else {
                            return Err(missing(position, &ty));
                        };
                        let name = cell.instance_name();
                        Selection::Cell {
                            by_address: matches!(
                                self.ownership.shape(&name, false),
                                Some(ValueShape::Record(_))
                            ),
                            contents: child(name, false),
                        }
                    }
                    None => return Err(missing(position, &ty)),
                }
            };
            pending.push(Step::Finish(id, selected));
            pending.extend(children);
        }
        let id = key(ty, embedded);
        edges.extend(self.direct[&id].iter().cloned());
        Ok(id)
    }
}

fn missing(position: &SourcePosition, ty: &str) -> ClickError {
    error_at(
        position,
        format!(
            "missing consuming Destruct contract for `{}`",
            display_rust_names(ty)
        ),
    )
}
