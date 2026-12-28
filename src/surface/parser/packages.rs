//! Typed patterns are ordered matches on a total Option observation. Both
//! proof and expression matches use the ordinary Some binding scope. There
//! is no term denoting the contents of an unsuccessful observation.
use super::*;
use crate::surface::PackageForm;

struct Arm<B> {
    target: ClickType,
    binding: String,
    body: B,
}

impl Parser {
    pub(super) fn starts_package_pattern(&self) -> bool {
        self.peek_ident() == Some("pack") && self.peek_next() == Some(&Token::LessThan)
    }

    /// The spelling emitted by raising a match scrutinee. This still returns
    /// Option<T> and needs a normal match to access the value.
    pub(super) fn parse_package_observation(&mut self) -> Result<SyntaxTerm, ClickError> {
        self.position += 2;
        let (target, _) = self.parse_click_type()?;
        self.expect(Token::GreaterThan)?;
        self.expect(Token::LParen)?;
        let operand = self.parse_contract_expression()?;
        self.expect(Token::RParen)?;
        Ok(PackageForm::Project(Box::new(target)).apply(operand))
    }

    fn package_arms<B>(
        &mut self,
        proof: bool,
        body: impl Fn(&mut Self) -> Result<B, ClickError>,
    ) -> Result<(Vec<Arm<B>>, B), ClickError> {
        let mut arms = Vec::new();
        while self.starts_package_pattern() {
            if arms.len() >= MATCH_NESTING_LIMIT {
                return Err(self.error("typed match nesting exceeds Click's supported depth"));
            }
            self.position += 2;
            let (target, parsed) = self.parse_click_type()?;
            self.expect(Token::GreaterThan)?;
            self.expect(Token::LParen)?;
            let binding = self.expect_ident("typed match binding")?;
            self.expect(Token::RParen)?;
            self.expect(Token::FatArrow)?;
            let scope = self.names.scope();
            let values = self.loop_proof_value_names.clone();
            self.names.shadow_outer_value(&binding);
            self.names
                .set_scoped(NameKind::ContractBinding, &binding, true);
            if proof {
                self.bind_proof_name(&binding, false)?;
            }
            if let Some(parsed) = parsed {
                self.names.bind_arm_type(
                    binding.clone(),
                    AlgebraicFieldType::C {
                        interface_type: parsed.interface_type,
                        object_class: self.declared_object_class(&parsed),
                    },
                );
            }
            let arm = body(self);
            self.names.end(scope);
            self.loop_proof_value_names = values;
            arms.push(Arm {
                target,
                binding,
                body: arm?,
            });
            if self.peek() == Some(&Token::Comma) {
                self.position += 1;
            } else if !proof && self.peek() != Some(&Token::RBrace) {
                return Err(self.error("expected `,` after a typed match arm"));
            }
        }
        if self.peek_ident() != Some("_") {
            return Err(self.error("a typed match requires a final `_` fallback"));
        }
        self.position += 1;
        self.expect(Token::FatArrow)?;
        let fallback = body(self)?;
        if self.peek() == Some(&Token::Comma) {
            self.position += 1;
        }
        self.expect(Token::RBrace)?;
        Ok((arms, fallback))
    }

    pub(super) fn parse_package_expression(
        &mut self,
        scrutinee: SyntaxTerm,
        bool_arms: bool,
    ) -> Result<SyntaxTerm, ClickError> {
        let (arms, mut body) = self.package_arms(false, |p| p.parse_branch_value(bool_arms))?;
        // Share a nontrivial scrutinee across successive observations. The
        // generated name is in a separate namespace from written bindings.
        let binder = (arms.len() > 1).then(SurfaceBinder::fresh);
        for Arm {
            target,
            binding,
            body: success,
        } in arms.into_iter().rev()
        {
            let mut binding = SurfaceBinder::from(binding);
            let (_, success) = self.close_result_binder([&mut binding], success)?;
            let operand = binder
                .as_ref()
                .map_or_else(|| scrutinee.clone(), SurfaceBinder::reference);
            body = SyntaxTerm::AlgebraicMatch {
                scrutinee: Box::new(PackageForm::Project(Box::new(target)).apply(operand)),
                arms: vec![
                    AlgebraicMatchArm {
                        type_name: "Option".into(),
                        variant: "Some".into(),
                        bindings: vec![binding],
                        body: success,
                    },
                    AlgebraicMatchArm {
                        type_name: "Option".into(),
                        variant: "None".into(),
                        bindings: vec![],
                        body,
                    },
                ],
            };
        }
        Ok(match binder {
            Some(name) => SyntaxTerm::Let {
                name,
                click_type: Some(ClickType::Algebraic(AlgebraicTypeApplication::concrete(
                    "any",
                ))),
                value: Box::new(scrutinee),
                body: Box::new(body),
            },
            None => body,
        })
    }

    pub(super) fn parse_package_proof(
        &mut self,
        scrutinee: SyntaxTerm,
        ensuring: Option<Vec<ProofAssertion>>,
    ) -> Result<ProofTactic, ClickError> {
        let (arms, mut fallback) =
            self.package_arms(true, Self::parse_possibly_empty_tactic_block)?;
        self.skip_redundant_semicolon();
        for Arm {
            target,
            binding,
            body,
        } in arms.into_iter().rev()
        {
            let observation = PackageForm::Project(Box::new(target)).apply(scrutinee.clone());
            fallback = vec![ProofTactic::Match(std::sync::Arc::new(ProofMatch {
                scrutinee: observation,
                ensuring: ensuring.clone(),
                arms: vec![
                    ProofInductionArm {
                        type_name: "Option".into(),
                        variant: "Some".into(),
                        bindings: vec![binding],
                        tactics: body,
                    },
                    ProofInductionArm {
                        type_name: "Option".into(),
                        variant: "None".into(),
                        bindings: vec![],
                        tactics: fallback,
                    },
                ],
            }))];
        }
        Ok(fallback.pop().expect("at least one typed pattern"))
    }
}
