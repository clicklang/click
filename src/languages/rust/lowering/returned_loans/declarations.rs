//! Resolve a contract against the signature and the library. A definition
//! has the separate obligation to return those very loans. Only it needs
//! the blocks that open them, retire siblings or reconstruct a result.
use super::*;
use crate::instrumentation::record_deterministic_work as work;
use crate::languages::rust::{LoanOpening, LoanProduct, LoanTarget, standard_library::handle};

const INVALID: &str = "returned loan does not match the function signature or opening contract";
const DIFFERENT: &str = "the returned borrow uses a different backing from its contract";

impl<'a> FunctionIndex<'a> {
    pub(super) fn declare(
        &mut self,
        f: &Function,
        declaration: &LoanResult<LoanOpening>,
    ) -> Result<Resolution<'a>, String> {
        if f.core_method.is_some() || f.instance_of.is_some() {
            return Err(INVALID.into());
        }
        let result = match declaration {
            LoanResult::Whole(opening) => LoanResult::Whole(self.whole(f, opening)?),
            LoanResult::Choice {
                guard,
                arms: [a, b],
            } => {
                if !matches!(f.return_type, Type::Enum { .. }) {
                    return Err("a returned loan choice requires an enum result".into());
                }
                if !f
                    .parameters
                    .get(*guard)
                    .is_some_and(|p| p.value_type == Type::Bool)
                {
                    return Err("a returned loan choice needs a boolean parameter".into());
                }
                choice(*guard, [self.whole(f, a)?, self.whole(f, b)?])?
            }
            LoanResult::Fields(openings) => {
                let fields = f.return_type.loan_fields().ok_or(INVALID)?;
                let mut used = BTreeSet::new();
                let mut ordered = BTreeMap::new();
                for opening in openings {
                    let mut origin = self.open(f, opening)?;
                    let first = match &opening.target {
                        LoanTarget::Result => return Err(INVALID.into()),
                        LoanTarget::Field(index) => {
                            let result = fields.get(*index).ok_or(INVALID)?;
                            self.project(f, &mut origin, result)?;
                            let LoanProjection::Path(path) = &mut origin.loan.projection else {
                                return Err(INVALID.into());
                            };
                            path.fields.insert(
                                0,
                                LoanField {
                                    index: *index,
                                    arity: fields.len(),
                                },
                            );
                            if !used.insert(*index) {
                                return Err("duplicate returned loan field".into());
                            }
                            *index
                        }
                        LoanTarget::Product(parts) => {
                            let handles = &origin.library.return_type;
                            let Type::Tuple { components } = handles else {
                                return Err(INVALID.into());
                            };
                            if components.len() != parts.len() || parts.is_empty() {
                                return Err("return every component of the opening".into());
                            }
                            let element = opening.call.element(f).ok_or(INVALID)?;
                            let mut first = fields.len();
                            let mut outputs = Vec::new();
                            for (part, ty) in parts.iter().zip(components) {
                                work(1);
                                if !used.insert(part.field) {
                                    return Err("duplicate returned loan field".into());
                                }
                                first = first.min(part.field);
                                let child = if let Some(call) = &part.child {
                                    let name = call.instance(element).ok_or(INVALID)?;
                                    let library =
                                        *self.functions.get(name.as_str()).ok_or(INVALID)?;
                                    Some((library, call.inputs.as_slice()))
                                } else {
                                    None
                                };
                                outputs
                                    .push(products::component(f, ty, fields, part.field, child)?);
                            }
                            // A contract giving back the original tuple
                            // also permits projecting just one of its halves
                            // through a further wrapper.
                            if openings.len() == 1
                                && handles == &f.return_type
                                && outputs
                                    .iter()
                                    .enumerate()
                                    .all(|(i, c)| c.field == i && c.child.is_none())
                            {
                                self.project(f, &mut origin, &f.return_type)?;
                                return Ok(Resolution::new(LoanResult::Whole(origin)));
                            }
                            origin.loan.projection =
                                LoanProjection::Product(Box::new(LoanProduct {
                                    arity: fields.len(),
                                    handles: handles.clone(),
                                    components: outputs,
                                    snapshot: None,
                                }));
                            self.forward(f, &mut origin, None, handles, &mut BTreeMap::new())?;
                            first
                        }
                    };
                    ordered.insert(first, origin);
                }
                if !used.into_iter().eq(fields
                    .iter()
                    .enumerate()
                    .filter_map(|(i, ty)| (!ty.is_scalar()).then_some(i)))
                {
                    return Err(
                        "provide a returned loan for each borrowed field of the result".into(),
                    );
                }
                let origins = ordered.into_values().collect::<Vec<_>>();
                check_backings(&origins)?;
                LoanResult::Fields(origins)
            }
        };
        Ok(Resolution::new(result))
    }

    fn whole(&mut self, f: &Function, opening: &LoanOpening) -> Result<Origin<'a>, String> {
        if opening.target != LoanTarget::Result {
            return Err(INVALID.into());
        }
        let mut origin = self.open(f, opening)?;
        self.project(f, &mut origin, &f.return_type)?;
        Ok(origin)
    }

    fn open(&self, f: &Function, opening: &LoanOpening) -> Result<Origin<'a>, String> {
        work(1);
        let call = &opening.call;
        let name = call
            .instance(call.element(f).ok_or(INVALID)?)
            .ok_or(INVALID)?;
        let library = *self.functions.get(name.as_str()).ok_or(INVALID)?;
        let mut origin = Origin::library(library).ok_or(INVALID)?;
        if call.inputs.len() > library.parameters.len()
            || call.inputs.len() <= origin.loan.expiry.arguments
            || !call
                .inputs
                .iter()
                .zip(&library.parameters)
                .all(|(arg, param)| input_matches(f, arg, &param.value_type))
        {
            return Err(INVALID.into());
        }
        origin.loan.arguments.truncate(call.inputs.len() - 1);
        origin.loan.rebind(&call.inputs)?;
        // A published origin alone makes no claim that the returned
        // payload is intact. The definition must prove its outputs.
        origin.loan.transparent = false;
        Ok(origin)
    }

    fn project(
        &mut self,
        f: &Function,
        origin: &mut Origin<'a>,
        result: &Type,
    ) -> Result<(), String> {
        // A sum can repackage the reference. The ordinary total
        // projection also checks the other variants and fields.
        let expected = &origin.library.return_type;
        let compatible = match (expected, result) {
            (Type::Reference { .. } | Type::Enum { .. }, Type::Enum { .. }) => {
                self.shapes.reference(expected)? == self.shapes.reference(result)?
            }
            (
                Type::Borrowed {
                    constructor: a,
                    element: x,
                },
                Type::Borrowed {
                    constructor: b,
                    element: y,
                },
            ) if !origin.loan.expiry.uses_result() => {
                x == y
                    && handle(a)
                        .zip(handle(b))
                        .is_some_and(|(a, b)| a.owner == b.owner && a.mutable == b.mutable)
            }
            _ => expected == result,
        };
        if !compatible {
            return Err(INVALID.into());
        }
        self.forward(f, origin, None, result, &mut BTreeMap::new())
    }

    /// Check the local escape sites without inferring another contract.
    /// Only the storage that escapes needs to be recovered in MIR. The
    /// proof of the resource clauses relates the actual slot, its value
    /// and the saved inputs to the published contract.
    pub(super) fn check_definition(&mut self, f: &'a Function) -> Result<(), String> {
        let Trace { paths, mut inputs } = trace_calls(f, &self.functions, &self.shapes)?;
        let conditional = paths.first().ok_or(NO_ORIGIN)?.0.guard.is_some();
        let mut roots = Vec::new();
        let mut children = Vec::new();
        let mut retired = BTreeMap::new();
        let mut rebuilt = BTreeSet::new();
        let mut actual = BTreeSet::new();
        let mut partial = Vec::new();
        for mut group in products::by_opening(paths) {
            let (mut call, target) = group.pop().ok_or(NO_ORIGIN)?;
            if target == f.name {
                return Err(NO_ORIGIN.into());
            }
            let source = &self.returns.get(target).ok_or(NO_ORIGIN)?.result;
            let args = arguments(f, call.block)?;
            roots.push(call.root());
            if !group.is_empty() {
                // Both halves reach the result, directly or through a
                // child. No sibling gets retired in this definition.
                for path in std::iter::once(&call).chain(group.iter().map(|(p, _)| p)) {
                    if let Some((block, _)) = path.child {
                        children.push(block);
                    }
                }
                call.projection = None;
            } else if call.child.is_some() {
                return Err(NO_ORIGIN.into());
            }
            rebuilt.append(&mut call.rebuilt);
            let mut backing = None;
            for origin in source.members() {
                work(1);
                let loan = &origin.loan;
                if !loan.forwardable() {
                    return Err(NO_ORIGIN.into());
                }
                let owner = inputs.owner(args.get(loan.receiver).ok_or(NO_ORIGIN)?)?;
                actual.insert((owner, loan.snapshot().is_some()));
                backing = Some((origin.library, owner));
            }
            if call.projection.is_some() || !call.nested.is_empty() {
                if !matches!(source, LoanResult::Whole(_)) {
                    return Err(NO_ORIGIN.into());
                }
                let (library, receiver) = backing.ok_or(NO_ORIGIN)?;
                partial.push((call, library, receiver));
            }
        }
        let promised = self.returns[&f.name]
            .result
            .members()
            .iter()
            .map(|origin| {
                work(1);
                (origin.loan.receiver, origin.loan.snapshot().is_some())
            })
            .collect::<BTreeSet<_>>();
        if actual != promised {
            return Err(DIFFERENT.into());
        }
        for (call, library, receiver) in partial {
            let result = match (&f.return_type, call.field) {
                (Type::Tuple { components }, Some(i)) => components.get(i).ok_or(NO_ORIGIN)?,
                (ty, None) => ty,
                _ => return Err(NO_ORIGIN.into()),
            };
            self.retire(f, &call, library, receiver, result, &mut retired)?;
        }
        let local = self.returns.get_mut(&f.name).expect("published loan");
        local.escapes = Some(Escapes::from_paths(conditional, roots, children));
        local.rebuilt = rebuilt;
        local.retired = retired;
        Ok(())
    }
}

pub(super) fn input_matches(f: &Function, arg: &LoanInput, expected: &Type) -> bool {
    match arg {
        LoanInput::Parameter(i) => f
            .parameters
            .get(*i)
            .is_some_and(|p| accepts(expected, &p.value_type)),
        LoanInput::Computed(expr) => {
            expected == &Type::Usize
                && input_matches(f, &expr.left, expected)
                && input_matches(f, &expr.right, expected)
        }
        LoanInput::Observed { receiver, observer } => {
            expected == &Type::Usize
                && f.parameters
                    .get(*receiver)
                    .and_then(|p| observer.instance(&p.value_type))
                    .is_some()
        }
        LoanInput::Usize(_) => expected == &Type::Usize,
    }
}
