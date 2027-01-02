//! Compose ordinary resource clauses for the verified definition. Match
//! the explicit inputs of a child to its parent's outputs. No new access
//! is assumed at a wrapper, including for shared projections.
use super::*;
use crate::languages::rust::{
    LoanPath, LoanProduct, LoanProjection, LoanResult, ReturnedLoan, names,
};

type Clause = Vec<Token>;

pub(super) struct LoanContracts<'a> {
    pub(super) library: &'a BTreeMap<String, Block<'a>>,
    pub(super) position: &'a SourcePosition,
    pub(super) parameters: Arc<[String]>,
    pub(super) projections: Arc<BTreeMap<LoanObserver, String>>,
}

impl LoanContracts<'_> {
    fn input(
        &self,
        input: LoanInput,
        alternative: Option<(usize, LoanInput)>,
    ) -> Result<Token, ClickError> {
        Ok(match input {
            LoanInput::Parameter(index) if alternative.is_none() => {
                let name = self
                    .parameters
                    .get(index)
                    .ok_or_else(|| error_at(self.position, "missing returned loan parameter"))?;
                Token::Ident(name.clone())
            }
            LoanInput::Usize(value) if alternative.is_none() => Token::UInt64Number(value),
            input => Token::RustLoanInput(Arc::new(BoundInput {
                input,
                alternative,
                parameters: self.parameters.clone(),
                projections: self.projections.clone(),
            })),
        })
    }

    fn clauses(
        &self,
        operation: &str,
        inputs: &[Vec<Token>],
        authority_only: bool,
    ) -> Result<Vec<Clause>, ClickError> {
        let (generic, arguments) = names::split_type_arguments(operation);
        let block = self
            .library
            .get(&generic)
            .ok_or_else(|| error_at(self.position, "missing returned loan interface"))?;
        if block.parameters_named.len() < inputs.len()
            || (block.parameters_named.len() > inputs.len()
                && (!authority_only || !authority_bound(block, inputs.len())))
            || block.names.len() != arguments.len()
            || block.parameters_named.iter().any(Option::is_none)
        {
            return Err(error_at(
                self.position,
                "incompatible returned loan interface",
            ));
        }
        let mut contract = Vec::new();
        write_specialized_contract(&mut contract, block, &arguments, inputs, None)?;
        let open = contract
            .iter()
            .position(|(t, _)| *t == Token::LBrace)
            .expect("the library block has a contract");
        Ok(split_clauses(&contract[open + 1..contract.len() - 1])
            .into_iter()
            .map(|clause| clause.into_iter().map(|(token, _)| token).collect())
            .collect())
    }

    fn authority(
        &self,
        operation: &str,
        inputs: &[Vec<Token>],
        transparent: bool,
    ) -> Result<Vec<Clause>, ClickError> {
        let mut output = Vec::new();
        for mut clause in self.clauses(operation, inputs, true)? {
            let Some(Token::Ident(access)) = clause.first_mut() else {
                continue;
            };
            match access.as_str() {
                "views" | "owns" | "consumes" | "produces" => {}
                // Only assumed interfaces can promise an opaque projection
                // or intact transfer. A definition proves the output and
                // identifies the source of any held view.
                "projects" => {
                    *access = "produces".into();
                    if !matches!(clause.last(), Some(Token::RustLoanSource(_))) {
                        return Err(error_at(
                            self.position,
                            "missing source of a projected loan",
                        ));
                    }
                }
                "moves_out" if transparent => clause[0] = Token::RustLoanMove,
                "moves_out" => *access = "produces".into(),
                "moves_in" => *access = "consumes".into(),
                _ => continue,
            }
            output.push(clause);
        }
        Ok(output)
    }

    pub(super) fn opening(
        &self,
        loan: &ReturnedLoan,
        result: &LoanResult,
    ) -> Result<Vec<Clause>, ClickError> {
        // A choice of the same operation carries one set of resources
        // indexed by the selected scalar inputs.
        let mut other = match result {
            LoanResult::Choice {
                guard,
                arms: [_, right],
            } if loan.operation == right.operation => Some((*guard, right.inputs())),
            _ => None,
        };
        let mut inputs = Vec::new();
        for input in loan.inputs() {
            let alternative = other.as_mut().and_then(|(guard, args)| {
                args.next()
                    .filter(|arg| *arg != input)
                    .map(|arg| (*guard, arg))
            });
            inputs.push(vec![self.input(input, alternative)?]);
        }
        let mut clauses = self.authority(&loan.operation, &inputs, loan.transparent)?;
        match &loan.projection {
            LoanProjection::Product(product) => self.compose(product, &inputs, &mut clauses)?,
            LoanProjection::Path(path) if !path.is_identity() => replace_result(&mut clauses, path),
            LoanProjection::Path(_) => {}
        }
        Ok(clauses)
    }

    /// A descriptor is a read-only call. Use the right hand sides of
    /// its field equalities as terms of the contract, including at generic
    /// instances. The opening proof must establish the same equalities.
    fn handles(
        &self,
        group: &LoanProduct,
        inputs: &[Vec<Token>],
    ) -> Result<Vec<Clause>, ClickError> {
        let mut handles = vec![None; group.components.len()];
        if let Some(snapshot) = &group.snapshot {
            for clause in self.clauses(snapshot, inputs, false)? {
                match &clause[..] {
                    [Token::Ident(kind), Token::Star, receiver]
                        if kind == "views" && inputs[0] == [receiver.clone()] => {}
                    [
                        Token::Ident(kind),
                        Token::Ident(name),
                        Token::Dot,
                        Token::Number(index),
                        Token::EqualEqual,
                        rhs @ ..,
                    ] if kind == "ensures" && name == "result" && !rhs.is_empty() => {
                        if handles
                            .get_mut(*index as usize)
                            .is_none_or(|entry| entry.replace(rhs.to_vec()).is_some())
                        {
                            return Err(error_at(self.position, "invalid loan descriptor field"));
                        }
                    }
                    [Token::Ident(kind), ..] if kind == "ensures" => {}
                    _ => {
                        return Err(error_at(
                            self.position,
                            "a loan descriptor must be read only",
                        ));
                    }
                }
            }
        }
        group
            .components
            .iter()
            .zip(handles)
            .map(|(part, handle)| {
                if part.child.is_some() {
                    handle.ok_or_else(|| error_at(self.position, "missing loan descriptor field"))
                } else {
                    Ok(vec![Token::RustLoanResult(Arc::new(LoanPath::field(
                        group.arity,
                        part.field,
                    )))])
                }
            })
            .collect()
    }

    fn compose(
        &self,
        group: &LoanProduct,
        inputs: &[Vec<Token>],
        parent: &mut Vec<Clause>,
    ) -> Result<(), ClickError> {
        let handles = self.handles(group, inputs)?;
        let mut views = vec![None; handles.len()];
        for clause in parent.iter_mut() {
            let mut tokens = &clause[..];
            let mut rendered = Vec::new();
            while let Some((first, rest)) = tokens.split_first() {
                crate::instrumentation::record_deterministic_work(1);
                if matches!(first, Token::Ident(name) if name == "result") {
                    let [Token::Dot, Token::Number(i), after @ ..] = rest else {
                        return Err(error_at(
                            self.position,
                            "expected a component of the parent loan",
                        ));
                    };
                    let index = *i as usize;
                    rendered.extend_from_slice(
                        handles
                            .get(index)
                            .ok_or_else(|| error_at(self.position, "missing parent component"))?,
                    );
                    if let Some(Token::RustLoanSource(label)) = clause.last() {
                        if views[index].as_ref().is_some_and(|source| source != label) {
                            return Err(error_at(
                                self.position,
                                "a loan component has more than one backing view",
                            ));
                        }
                        views[index] = Some(label.clone());
                    }
                    tokens = after;
                } else {
                    rendered.push(first.clone());
                    tokens = rest;
                }
            }
            *clause = rendered;
        }
        let mut outputs = Vec::new();
        for ((part, handle), projected) in group.components.iter().zip(handles).zip(views) {
            let Some(child) = &part.child else { continue };
            let mut values = vec![handle];
            for argument in &child.arguments {
                values.push(vec![self.input(argument.clone(), None)?]);
            }
            if child.inherited {
                values.push(inputs[0].clone());
            }
            let mut clauses = self.authority(&child.operation, &values, false)?;
            replace_result(&mut clauses, &LoanPath::field(group.arity, part.field));
            for mut clause in clauses {
                let [Token::Ident(access), args @ ..] = &clause[..] else {
                    unreachable!()
                };
                match access.as_str() {
                    "produces" => {
                        if let Some(Token::RustLoanSource(label)) = clause.last_mut() {
                            *label = projected.clone().ok_or_else(|| {
                                error_at(self.position, "a subloan needs a parent view")
                            })?;
                        }
                        outputs.push(clause);
                    }
                    // The child borrows the parent's projection. Both
                    // holds must be proved at the wrapper boundary.
                    "views"
                        if projected.is_some()
                            && matches!(args.last(), Some(Token::RustLoanSource(_))) => {}
                    "owns" | "views" if parent.contains(&clause) => {}
                    "consumes" => {
                        let Some(position) = parent.iter().position(|output| {
                            matches!(&output[..], [Token::Ident(kind), resource @ ..]
                                if kind == "produces" && resource == args)
                        }) else {
                            return Err(error_at(
                                self.position,
                                "a subloan must consume a parent permission",
                            ));
                        };
                        parent.remove(position);
                    }
                    _ => {
                        return Err(error_at(
                            self.position,
                            "incompatible resource input for a subloan",
                        ));
                    }
                }
            }
        }
        parent.extend(outputs);
        Ok(())
    }
}

fn replace_result(clauses: &mut [Clause], path: &LoanPath) {
    let result = Arc::new(path.clone());
    for token in clauses.iter_mut().flatten() {
        if matches!(&*token, Token::Ident(name) if name == "result") {
            *token = Token::RustLoanResult(result.clone());
        }
    }
}

/// An opening can take a scalar used only by its preconditions or value
/// guarantees. A forwarding definition instantiates just the resources.
/// Never leave a formal free in those clauses, even if the surrounding
/// function happens to have a parameter with that name.
fn authority_bound(block: &Block<'_>, supplied: usize) -> bool {
    let mut depth = 0usize;
    let mut start = false;
    let mut resource = false;
    for ((token, _), binding) in block.contract.iter().zip(&block.bindings) {
        crate::instrumentation::record_deterministic_work(1);
        if start {
            resource = !matches!(token,Token::Ident(name) if name=="requires" || name=="ensures");
            start = false;
        }
        match token {
            Token::LBrace => {
                depth += 1;
                start = depth == 1;
            }
            Token::RBrace => depth = depth.saturating_sub(1),
            Token::Semicolon if depth == 1 => start = true,
            _ if resource && matches!(binding,Binding::Value(n) if *n>=supplied) => return false,
            _ => {}
        }
    }
    true
}
