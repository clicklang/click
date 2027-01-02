//! Ordinary selected-premise proofs for the specialized arithmetic planner.
//! Plans select explicit inputs; only ordinary steps establish their results.
use super::*;

use crate::kernel::proof::arithmetic_special::{SpecialArithmeticNode, SpecialArithmeticPlan};

/// Look at the mathematical spine only. A native observation, call or
/// memory read is a single operand here, regardless of how it is printed.
pub(super) fn needs_distribution(operands: [crate::kernel::SharedIntegerTerm; 2]) -> bool {
    use crate::kernel::{IntegerNode, KernelIntegerOperator as Op};
    let mut pending = Vec::from(operands);
    let mut seen = std::collections::HashSet::new();
    while let Some(term) = pending.pop() {
        if crate::instrumentation::deadline_exceeded_with_work(1) {
            return false;
        }
        if !seen.insert(term.id()) {
            continue;
        }
        match term.node() {
            IntegerNode::Binary(Op::Multiply, a, b) => {
                if [&a, &b].iter().any(|term| {
                    matches!(term.node(), IntegerNode::Binary(Op::Add | Op::Subtract, ..))
                }) {
                    return true;
                }
                pending.extend([a, b]);
            }
            IntegerNode::Binary(Op::Add | Op::Subtract, a, b) => pending.extend([a, b]),
            IntegerNode::Negate(a) => pending.push(a),
            _ => {}
        }
    }
    false
}

/// The rule's indices address the original selection. Project the pairs
/// together in rule order, including a relation that precedes its bounds.
fn selected(
    pairs: &[(Proposition, SyntaxProposition)],
    indices: impl IntoIterator<Item = usize>,
) -> Option<Vec<CitedPremise>> {
    indices
        .into_iter()
        .map(|index| pairs.get(index).map(CitedPremise::from_pair))
        .collect()
}

impl<'a> crate::surface::proof::ProofSearch<'a> {
    pub(in crate::surface::proof) fn apply_specialized_composition(
        proof: &Proof<'a>,
        plan: &SpecialArithmeticPlan,
        pairs: &[(Proposition, SyntaxProposition)],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("apply_specialized_composition");
        // One primitive rule, planned for the current goal. Its result
        // already is the focus, so there is no intermediate goal to open.
        let [node] = plan.nodes.as_slice() else {
            return Ok(None);
        };
        use SpecialArithmeticNode::*;
        let Some(premises) = (match node {
            IntegerCastIdentity { bounds, .. }
            | UnsignedSumBound { bounds, .. }
            | SignedDefined { bounds, .. } => selected(pairs, bounds.iter().copied()),
            PointerTranslation {
                relation, bounds, ..
            }
            | PointerWordEquality {
                relation,
                alignments: bounds,
                ..
            } => selected(
                pairs,
                std::iter::once(*relation).chain(bounds.iter().copied()),
            ),
            PointerAlignment { premise, .. } => selected(pairs, premise.iter().copied()),
            PointerWordFromAlignment { alignments, .. } => {
                selected(pairs, alignments.iter().copied())
            }
            FloatReflexive { finite, .. } => selected(pairs, [*finite]),
            // The interval planner supplies the explicit laws for this route.
            FloatBound { .. } => return Ok(None),
        }) else {
            return Ok(None);
        };
        match node {
            PointerTranslation { .. } => Self::try_pointer_translation_using(proof, &premises),
            PointerAlignment { .. }
            | PointerWordEquality { .. }
            | PointerWordFromAlignment { .. } => Self::try_address_words_using(proof, &premises),
            UnsignedSumBound { .. } => Self::try_widened_unsigned_sum_using(proof, &premises),
            SignedDefined { width, .. } => {
                Self::try_signed_definedness_bounds(proof, *width, premises)
            }
            IntegerCastIdentity { .. } | FloatReflexive { .. } => {
                let cast = matches!(node, IntegerCastIdentity { .. });
                if (cast
                    && proof
                        .goal()
                        .is_some_and(crate::surface::planning::solve::computes_with_known))
                    || Self::known_bridge_using(proof, &premises)?
                {
                    return proof.driver().apply_step(ProofStep::CloseByFact).map(Some);
                }
                if cast {
                    return attempt::candidate_outcome(
                        Self::try_bounded_observation_identity_using(proof, &premises),
                    )
                    .map(Option::flatten);
                }
                Ok(None)
            }
            FloatBound { .. } => Ok(None),
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::surface::without_implicit_solve;
    use crate::surface::*;

    #[test]
    fn selected_indices_keep_the_original_premise_and_spelling() {
        let pair = |name: &str| {
            (
                crate::kernel::Proposition::Predicate {
                    name: name.to_owned(),
                    arguments: Vec::new(),
                },
                SyntaxProposition::PredicateCall {
                    name: name.to_owned(),
                    arguments: Vec::new().into(),
                },
            )
        };
        let pairs = [pair("unused"), pair("bound"), pair("relation")];
        let cited = super::selected(&pairs, [2, 1]).unwrap();
        assert_eq!(cited.len(), 2);
        for (item, index) in cited.iter().zip([2, 1]) {
            assert_eq!(item.kernel, pairs[index].0);
            assert_eq!(item.spelling, pairs[index].1);
        }
        assert!(super::selected(&pairs, [1, 3]).is_none());
    }

    fn replay(parameters: &str, requirements: &str, goal: &str, listed: &str) {
        let source = format!(
            "theorem specialized({parameters}) {{ {requirements} ensures {goal} by {{ deduce({listed}); }} }}"
        );
        let expanded = expand_c_claim_source_by_label(
            &source,
            &[],
            &crate::surface::claim_labels::claim(&source, &[], "ensures"),
        )
        .unwrap_or_else(|e| panic!("{}\n{source}", e.message()));
        assert!(!expanded.contains("solve("), "{expanded}");
        without_implicit_solve(|| verify_c_sources(&expanded, &[]))
            .unwrap_or_else(|e| panic!("{}\n{expanded}", e.message()));
    }
    #[test]
    fn pointer_word_laws_have_explicit_applications() {
        let source = r#"
        theorem mask(p: int32*, word: uint64) {
            requires aligned(p, 8);
            ensures ((address(p) + word) & 7u64) == (word & 7u64) by {
                apply(click::integer::uint64_mask_add_low(address(p), word, 7u64));
                close();
            }
        }
        theorem offset(p: int32*, i: int32) {
            ensures address(p + i) == ((address(p) + (i as uint64) * 4u64) as uint64) by {
                apply(click::integer::int32_pointer_add_address_int32(p, i));
                close();
            }
        }
        "#;
        without_implicit_solve(|| verify_c_sources(source, &[]))
            .unwrap_or_else(|e| panic!("{}", e.message()));
    }
    #[test]
    fn address_word_replay_preserves_a_pointer_read_from_a_word() {
        let c = [(
            "tag.c",
            r#"struct node { unsigned long word; };
            void tag(struct node *parent) {
                struct node *p = (struct node *)parent->word;
                if (p) parent->word = (unsigned long)p | 1;
            }"#,
        )];
        let source = r#"verifying "tag.c";
            void tag(struct node* parent) {
                owns parent->word;
                requires aligned((parent->word as (struct node*)), 8);
            } by {
                step();
                step();
                have aligned(p, 8) by close();
                have (address(p) | 1) == address(p) + 1 by {
                    deduce(aligned(p, 8));
                }
            }"#;
        let expanded = crate::surface::claim_labels::expand_claim(source, &c, "} ‸by {");
        assert!(expanded.contains("uint64_or_disjoint("), "{expanded}");
        without_implicit_solve(|| verify_c_sources(&expanded, &c))
            .unwrap_or_else(|error| panic!("{}\n{expanded}", error.message()));
    }

    #[test]
    fn an_opaque_record_address_expands_without_a_layout() {
        let source = r#"
            theorem tagged(p: struct node*, word: uint64) {
                requires aligned(p, 8);
                ensures (((word & 1) | address(p)) & 1) == (word & 1) by {
                    deduce(aligned(p, 8));
                }
            }
        "#;
        let expanded = expand_c_claim_source_by_label(
            source,
            &[],
            &crate::surface::claim_labels::claim(source, &[], "ensures"),
        )
        .unwrap();
        assert!(!expanded.contains("byte_offset(p, 0)"), "{expanded}");
        without_implicit_solve(|| verify_c_sources(&expanded, &[])).unwrap();
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 1.2s in the parallel gate"]
    fn pointer_alignment_and_tagged_words_expand_without_normalize() {
        let mut failures = Vec::new();
        for (requirements, goal, listed) in [
            (
                "requires aligned(p,8);",
                "(address(p + 2) & 7u64) == 0u64",
                "aligned(p,8)",
            ),
            (
                "requires aligned(p,8);",
                "(address(p + 1) & 7u64) != 0u64",
                "aligned(p,8)",
            ),
            (
                "requires aligned(p,8);",
                "(address(p) & 3u64) == 0u64",
                "aligned(p,8)",
            ),
            (
                "requires aligned(p,8);",
                "(((word & 7u64) | address(p)) & 3u64) == (word & 3u64)",
                "aligned(p,8)",
            ),
            (
                "requires aligned(p,8);",
                "((address(p) | 3u64) & 18446744073709551612u64) == address(p)",
                "aligned(p,8)",
            ),
            (
                "requires aligned(p,8);",
                "((address(p) + 5u64) & 7u64) == 5u64",
                "aligned(p,8)",
            ),
            (
                "requires aligned(p,8);",
                "((address(p) + 5u64) & 18446744073709551612u64) == ((address(p) + 4u64) as uint64)",
                "aligned(p,8)",
            ),
            (
                "requires aligned(p,8);",
                "(address(p) | 1u64) != (address(p) | 2u64)",
                "aligned(p,8)",
            ),
            (
                "requires aligned(p,8); requires word == (address(p) | 3u64);",
                "(word & 18446744073709551608u64) == address(p)",
                "aligned(p,8), word == (address(p) | 3u64)",
            ),
            (
                "requires aligned(p,8);",
                "(address(p + -2) & 7u64) == 0u64",
                "aligned(p,8)",
            ),
        ] {
            let source = format!(
                "theorem tagged(p: int32*, word: uint64) {{ {requirements} ensures {goal} by {{ deduce({listed}); }} }}"
            );
            match expand_c_claim_source_by_label(
                &source,
                &[],
                &crate::surface::claim_labels::claim(&source, &[], "ensures"),
            ) {
                Ok(expanded) => {
                    if expanded.contains("normalize(") || expanded.contains("solve(") {
                        failures.push(expanded);
                        continue;
                    }
                    if let Err(e) = without_implicit_solve(|| verify_c_sources(&expanded, &[])) {
                        failures.push(format!("{}\n{expanded}", e.message()));
                    }
                }
                Err(e) => failures.push(format!("{}\n{source}", e.message())),
            }
        }
        assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.7s in the parallel gate"]
    fn returning_pointer_alignment_replays_without_normalize() {
        let c = [("bump.c", "int32* bump(int32* p) { return p + 2; }")];
        let source = "verifying \"bump.c\"; int32* bump(int32* p) { requires viewable(p[0..3]); views p[0..3]; requires aligned(p,8); ensures aligned(result,8) by { step_until(function.exit); deduce(aligned(p,8)); } }";
        let expanded = expand_c_claim_source_by_label(
            source,
            &c,
            &crate::surface::claim_labels::claim(source, &c, "ensures"),
        )
        .unwrap_or_else(|e| panic!("{}", e.message()));
        assert!(!expanded.contains("normalize("), "{expanded}");
        assert!(!expanded.contains("solve("), "{expanded}");
        without_implicit_solve(|| verify_c_sources(&expanded, &c))
            .unwrap_or_else(|e| panic!("{}\n{expanded}", e.message()));
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.7s in the parallel gate"]
    fn tagged_word_field_read_expands_without_normalize() {
        let c = [(
            "untag.c",
            "struct node { unsigned long word; }; unsigned long untag(struct node* node, struct node* next) { return node->word & ~7UL; }",
        )];
        let source = r#"verifying "untag.c";
        unsigned long untag(struct node* node, struct node* next) {
            requires node != 0;
            requires aligned(next,8);
            requires node->word == address(next) + 3;
            views node->word;
            ensures result == address(next) by {
                step_until(function.exit);
                deduce(node->word == address(next) + 3, aligned(next,8));
            }
        }"#;
        let expanded = expand_c_claim_source_by_label(
            source,
            &c,
            &crate::surface::claim_labels::claim(source, &c, "ensures"),
        )
        .unwrap_or_else(|e| panic!("{}", e.message()));
        assert!(!expanded.contains("normalize("), "{expanded}");
        assert!(!expanded.contains("solve("), "{expanded}");
        without_implicit_solve(|| verify_c_sources(&expanded, &c))
            .unwrap_or_else(|e| panic!("{}\n{expanded}", e.message()));
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 2.1s in the parallel gate"]
    fn address_word_expansion_keeps_alignment_and_mask_guards() {
        for (requires, goal, listed) in [
            (
                "requires aligned(p,8);",
                "((address(p) + 5u64) & 7u64) == 5u64",
                "",
            ),
            (
                "requires aligned(q,8);",
                "((address(p) + 5u64) & 7u64) == 5u64",
                "aligned(q,8)",
            ),
            (
                "requires aligned(p,4);",
                "((address(p) + 5u64) & 7u64) == 5u64",
                "aligned(p,4)",
            ),
            (
                "requires aligned(p,8);",
                "((address(p) + 5u64) & 7u64) == 6u64",
                "aligned(p,8)",
            ),
        ] {
            let source = format!(
                "theorem bad(p: int32*,q: int32*) {{ {requires} ensures {goal} by {{ deduce({listed}); }} }}"
            );
            assert!(verify_c_sources(&source, &[]).is_err(), "{source}");
        }
        let source = "theorem bad(base: uint64,tag: uint64) { requires (base & 5u64) == 0u64; ensures ((base + tag) & 5u64) == (tag & 5u64) by { apply(click::integer::uint64_mask_add_low(base,tag,5u64)); } }";
        assert!(verify_c_sources(source, &[]).is_err());
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: scalar pointer widths and native index formats with strict expansion replay"]
    fn scalar_pointer_offset_laws_expand_across_supported_widths() {
        for (ty, width) in [
            ("uint8", 1),
            ("int8", 1),
            ("uint16", 2),
            ("int16", 2),
            ("uint32", 4),
            ("int32", 4),
            ("uint64", 8),
            ("int64", 8),
            ("float", 4),
            ("double", 8),
        ] {
            for index in ["int32", "int64"] {
                let alignment = width * 2;
                let mask = width - 1;
                let source = format!(
                    "theorem offset(p: {ty}*,i: {index}) {{ requires aligned(p,{alignment}); ensures (address(p + i) & {mask}u64) == 0u64 by {{ deduce(aligned(p,{alignment})); }} }}"
                );
                let expanded = expand_c_claim_source_by_label(
                    &source,
                    &[],
                    &crate::surface::claim_labels::claim(&source, &[], "ensures"),
                )
                .unwrap_or_else(|e| panic!("{}\n{source}", e.message()));
                assert!(!expanded.contains("normalize("), "{expanded}");
                assert!(!expanded.contains("solve("), "{expanded}");
                without_implicit_solve(|| verify_c_sources(&expanded, &[]))
                    .unwrap_or_else(|e| panic!("{}\n{expanded}", e.message()));
            }
        }
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.6s in the parallel gate"]
    fn polynomial_distribution_expands_into_ordinary_rewrites() {
        replay(
            "a: Integer, b: Integer",
            "",
            "(a + b) * (a - b) == a * a - b * b",
            "",
        );
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: specialized arithmetic expansion and strict fresh replay matrix"]
    fn specialized_rules_expand_and_replay_without_certificates() {
        replay(
            "a: Integer, b: Integer, f: Integer",
            "requires a <= b; requires f <= 0;",
            "b * f <= a * f",
            "a <= b, f <= 0",
        );
        replay(
            "n: Integer, d: Integer, b: Integer",
            "requires d != 0; requires 1 <= d; requires b * d <= n;",
            "b <= truncating_quotient(n,d)",
            "b * d <= n, 1 <= d",
        );
        replay(
            "x: Integer, k: Integer",
            "requires 0 <= x; requires 0 <= k;",
            "truncating_quotient(x + 3 * k,3) == truncating_quotient(x,3) + k",
            "0 <= x, 0 <= k",
        );
        replay(
            "p: int32*, word: uint64",
            "requires aligned(p,8);",
            "(((word & 7) | address(p)) & 3) == (word & 3)",
            "aligned(p,8)",
        );
        replay(
            "x: Integer, y: Integer",
            "requires -5 <= x; requires x <= 7; requires 2 <= y; requires y <= 4;",
            "truncating_quotient(x,y) <= 3",
            "-5 <= x, x <= 7, 2 <= y, y <= 4",
        );
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.6s in the parallel gate"]
    fn specialized_normalization_refuses_missing_evidence_and_false_identities() {
        for source in [
            "theorem bad(a: Integer,b: Integer,f: Integer) { requires a <= b; ensures b*f <= a*f by { deduce(a <= b); } }",
            "theorem bad(x: Integer,k: Integer) { requires 0 <= k; ensures truncating_quotient(x + 3*k,3) == truncating_quotient(x,3)+k by { deduce(0 <= k); } }",
            "theorem bad(a: Integer,b: Integer) { ensures (a+b)*(a-b) == a*a+b*b by { close(); } }",
            "theorem bad(p: int32*, q: int32*, r: int32*) { requires p == q; requires q == r; ensures p == r by { deduce(p == q); } }",
        ] {
            assert!(verify_c_sources(source, &[]).is_err(), "{source}");
        }
    }
}

#[cfg(test)]
mod historical_read_tests {
    #[cfg(not(feature = "fast-gate"))]
    use crate::surface::*;
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: global entry observation identity and strict replay"]
    fn historical_global_observations_expand_from_range_guards() {
        let c = "int32 counter = 3; int32 bump() { counter = counter + 1; return counter; }";
        let source = r#"verifying "counter.c";
            int32 bump() {
                requires counter < 1000; owns counter;
                ensures result == old(counter) + 1;
            } by {
                step_until(function.exit);
                close();
            }"#;
        let expanded = expand_c_claim_source(
            source,
            &[("counter.c", c)],
            "bump",
            ContractProofClaim::Grouped,
        )
        .unwrap_or_else(|e| panic!("{}", e.message()));
        assert!(!expanded.contains("solve("), "{expanded}");
        without_implicit_solve(|| verify_c_sources(&expanded, &[("counter.c", c)]))
            .unwrap_or_else(|e| panic!("{}\n{expanded}", e.message()));
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: historical loop measure expansion and strict replay"]
    fn historical_loop_measure_expands_and_replays_ordinary() {
        let c = "struct box { int32 len; }; int32 drain(struct box* box) { while (box->len > 0) { box->len = box->len - 1; } return box->len; }";
        let source = r#"verifying "drain.c";
            int32 drain(struct box* box) {
                owns box->len;
                requires box->len >= 0;
                ensures result == 0;
            } by {
                loop {
                    decreases box->len;
                    invariant 0 <= box->len;
                    initialize by close();
                    maintain by {
                        have 0 <= to_integer(box->len - 1);
                        step();
                    }
                }
                step();
                close();
            }"#;
        let expanded = expand_c_claim_source(
            source,
            &[("drain.c", c)],
            "drain",
            ContractProofClaim::Grouped,
        )
        .unwrap_or_else(|e| panic!("{}", e.message()));
        assert!(!expanded.contains("solve("), "{expanded}");
        without_implicit_solve(|| verify_c_sources(&expanded, &[("drain.c", c)]))
            .unwrap_or_else(|e| panic!("{}\n{expanded}", e.message()));
    }
}
