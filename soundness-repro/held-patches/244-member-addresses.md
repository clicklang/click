# Row 244, second half: design and experimental patch (lane 9)

B. Member addresses, option (a), design only, nothing built.

Design check
- Part: tactic checking (fast), plus the strict claim in lowering.
- Meaning: `defined(&q->c)` states that `q`'s bounds cover the member, in every state. A `requires` assumes it at entry, as now.
- Step: name the held range, for example `apply(separation::member_defined(memory(q[0..1]), &q->c))` (name open). It checks that the state holds that exact range, owned or viewed, that the member's bytes lie inside it, and that the range's pointer and `q` share the same bounds. It then adds the claim as a fact.
- Must NOT be a pure axiom from `viewable(R)`: rows 239 and 244 show pure claims about memory outliving it, and equal addresses do not give equal bounds.
- Fast: one lookup keyed by the named resource; containment by the constant member offset. Nothing enumerated. Scaling test: 16, 64, 256 and 1,024 unrelated ranges, then the same number of ranges on the same pointer, in deterministic work units; hit and miss.
- Slow: `close()` could try the range at the claim's own base, under its existing budget; `click expand` writes the step.
- Fact-stable: the claim's term reads no facts and no resources.
- Failure: "`defined(&q->c)` needs a held range that contains the member; name it with ...".
- Open: at a call the resources must be the caller's, before transfer, so the step has to run before the call. Whether today's exact-resource index can be keyed this way is unchecked.

rbtree edit: `rbtree_size_recompute_model.click` has four `step(compute_size, ...)` calls. Each caller holds the `size` cell inside the folded `metadata: size_metadata(node)`. So before each call: unfold `metadata`, take the step naming `(node as (uint8 *) as (struct sized_node *))->size`, fold it back. Not tried. The cell is named through casts, so the same-bounds check may refuse it; try this first. If it does, the theorem's contract would need `requires defined(&node->size)`, which changes a claim.

Patch (on a0f4ce708c): the two files below, plus `CLAIM_MEMBER_COVERAGE: Self = Self(1 << 13)` in `ReasoningPolicy` (primitives.rs), plus in `root` of operation_defined.rs: if the expression is `SpecExpression::ObjectAddress`, or a program `AddressOf` or `CheckedObjectAddress`, evaluate under `definedness_context(assumptions).claim_member_coverage()`. Known gap: `theorem t(q: struct S*) { ensures defined(&q[3].c) by { close(); } }` still verifies with it.
```diff
--- a/src/kernel/assumptions.rs
+++ b/src/kernel/assumptions.rs
@@ -6902,6 +6902,15 @@ impl PureFactContext {
             .contains(ReasoningPolicy::ASSUME_ENTRY_CLAUSE_SPANS)
     }
 
+    pub(crate) fn claim_member_coverage(self) -> Self {
+        self.with_reasoning_policy(ReasoningPolicy::CLAIM_MEMBER_COVERAGE)
+    }
+
+    pub(crate) fn claims_member_coverage(&self) -> bool {
+        self.reasoning_policy
+            .contains(ReasoningPolicy::CLAIM_MEMBER_COVERAGE)
+    }
+
     /// Project a held resource's body using the domains its fold established.
--- a/src/kernel/eval/operators.rs   (subobject_paths; make `obligations` mut)
@@ -7130,6 +7130,20 @@
             {
                 facts.push(ExecutionPureFact::new(coverage));
             }
+        } else if assumptions.claims_member_coverage() {
+            if let Some(coverage) =
+                pointer.opaque_coverage_fact(&MemoryRange::new_with_element_width(
+                    pointer.address().clone(),
+                    &int32_literal(0u32),
+                    &int32_literal(width),
+                    1,
+                ))
+            {
+                obligations.push(ProofObligation::new(coverage));
+            }
         } else if !crate::kernel::eval::SpecificationAccessScope::is_active() {
```
Must-fail tests. The first two are refused with the patch and accepted without it; the third is the gap above, called as `apply(t(x))` from a function with `struct S x[2]`.
1. The program from my 15:3x message: `g` requires `defined(&q->c)`, `f` requires nothing and calls `g(q)`, `main` calls `f(x + 2)`. Expect: "precondition clause 1 of `g`".
2. `void g(struct S* q) { ensures defined(&q->c); }` with an empty body, called as `g(x + 2)` by `f`, which returns 0 with `ensures result == 7`. Expect: "`ensures defined(&(q->c))` failed".

