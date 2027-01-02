//! Resolve a contract against the signature and the library. A definition
//! has the separate obligation to return those very loans. Only it needs
//! the blocks that open them, retire siblings or reconstruct a result.
use super::*;
use crate::instrumentation::record_deterministic_work as work;
use crate::languages::rust::{LoanOpening, LoanProduct, LoanTarget, standard_library::handle};

const INVALID: &str = "returned loan does not match the function signature or opening contract";
const DIFFERENT: &str = "the implementation returns a different loan from the declared origin";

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
        if call.inputs.len() != library.parameters.len()
            || !call
                .inputs
                .iter()
                .zip(&library.parameters)
                .all(|(arg, param)| input_matches(f, arg, &param.value_type))
        {
            return Err(INVALID.into());
        }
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

    pub(super) fn check_definition(&mut self, f: &'a Function) -> Result<(), String> {
        let mut contract = self.returns.remove(&f.name).expect("published loan");
        self.resolve(f)?;
        let local = self.returns.get_mut(&f.name).expect("resolved body");
        match (&contract.result, &local.result) {
            (LoanResult::Whole(_), LoanResult::Whole(_)) => {}
            (LoanResult::Fields(a), LoanResult::Fields(b)) if a.len() == b.len() => {}
            (LoanResult::Choice { guard: a, .. }, LoanResult::Choice { guard: b, .. })
                if a == b => {}
            _ => return Err(DIFFERENT.into()),
        }
        for (claim, body) in contract
            .result
            .members_mut()
            .iter_mut()
            .zip(local.result.members())
        {
            let (a, b) = (&claim.loan, &body.loan);
            if a.operation != b.operation
                || a.receiver != b.receiver
                || a.arguments != b.arguments
                || a.projection != b.projection
            {
                return Err(DIFFERENT.into());
            }
            claim.block = body.block;
        }
        local.result = contract.result;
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
