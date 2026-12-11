# Address-only `rewrite` splices an unspellable mixed-provenance `Pointer`

Soundness: incomplete. Click constructs a kernel `Pointer` value combining a
null address with a non-null provenance from an unrelated pure-function
derivation, causing `close()` and `rewrite` to reject a true theorem goal. No
false claim is accepted: the mismatched provenance makes the goal strictly
harder to match, and the theorem verifies when the rewrite is omitted.

## Violated invariant

Per [`design/pointer-model.md`](../design/pointer-model.md) and the
[raise-lower principle](../docs/internals/raise-lower-principle.md):

- Every kernel pointer value must come from a real language derivation, and
  null has no provenance. There is no constructor that combines one pointer's
  address with another pointer's provenance; a pointer the raiser cannot spell
  from its derivation is a defect.
- Specification `p == q` is pointer value equality (address and provenance),
  whereas address equality (`address(p) == address(q)`) compares addresses only
  and cannot replace a provenance-carrying `Pointer` value with one from an
  unrelated base.
- Every fact a proof state holds and every goal it focuses must have a Click
  spelling that lowers back to it, and `--trace-proof` must not render two
  unequal kernel terms identically when that difference causes a refusal.

## Reproduction

```c
struct node {
    int value;
};
```

```click
verifying "repro_ptr_splice.c";

spec enum Ctx {
    Top,
    Child(struct node*),
}

function ctx_id(c: Ctx) -> struct node* {
    match c {
        Ctx::Top => 0,
        Ctx::Child(p) => p,
    }
}

function ctx_is(c: Ctx, p: struct node*) -> int32 {
    match c {
        Ctx::Top => if p == 0 { 1 } else { 0 },
        Ctx::Child(id) => if p == id { 1 } else { 0 },
    }
}

theorem ctx_is_self(c: Ctx) {
    ensures ctx_is(c, ctx_id(c)) == 1 by {
        match c {
            Ctx::Top => {
                rewrite(c, Ctx::Top);
                reveal(ctx_id(Ctx::Top));
                rewrite(ctx_id(Ctx::Top), 0);
                reveal(ctx_is(Ctx::Top, 0));
                close();
            },
            Ctx::Child(p) => {
                rewrite(c, Ctx::Child(p));
                reveal(ctx_id(Ctx::Child(p)));
                reveal(ctx_is(Ctx::Child(p), ctx_id(Ctx::Child(p))));
                close();
            },
        }
    }
}
```

Running `click verify --trace-proof ctx_is_self repro_ptr_splice.click` fails at
`close();` in the `Ctx::Top` arm with:

```text
unsuccessful search:
  `close()` failed for `repro_ptr_splice.click:23:5 (in ctx_is_self)`
  could not establish an internal int32 equality goal with no Click spelling
```

In the trace, the focused goal and the available premise from
`reveal(ctx_is(Ctx::Top, 0))` render identically:

```text
goal: int32 =(ctx_is(Ctx::Top, array-ref<int32>(ptr<int32*>(0))), 1) is true
premises in scope (showing 3 of 3):
  int32 =(ctx_is(Ctx::Top, array-ref<int32>(ptr<int32*>(0))), 1) is true
  value#1 = 0 is true
  c == Ctx::Top
```

Inserting `rewrite(ctx_is(Ctx::Top, 0), 1);` before `close();` also fails with
``rewrite` equality does not occur in the current goal`, even though the trace
renders `equality:` and `goal:` byte-for-byte identically.

### Mechanism

1. Surface `p == q` lowers to address equality
   (`pointer_equality_condition(left.address(), right.address())` in
   `src/kernel/spec.rs`), and `reveal(ctx_id(Ctx::Top))` adds an address
   equality (`value#1 = 0` where `value#1 = ctx_id(Ctx::Top) + 0 bytes`)
   rather than a complete pointer-value equality.
2. `ctx_is(Ctx::Top, ctx_id(Ctx::Top))` passes its pointer argument as
   `PureFunctionArgument::ArrayRef { point: None, pointer: ProgramValue::Pointer(..), .. }`,
   whose equality compares both `address` and `provenance`.
3. `TermRewrite::value` (`src/kernel/proof/term_rewrite.rs`, under
   `ProgramValue::Pointer`) runs an address-only rewrite (`pointer_exact` with
   `pointer_value_exact: None`) by replacing `v.address()` with `0` while
   keeping `v.provenance()` as `ctx_id(Ctx::Top)`.
4. That produces the illegal kernel pointer
   `Pointer { address: 0, provenance: ctx_id(Ctx::Top) }`, which has no Click
   spelling (causing `surface_goal()` to return `None`) and does not equal
   `Pointer { address: 0, provenance: 0 }` from `reveal(ctx_is(Ctx::Top, 0))`.
5. `src/surface/proof_diagnostics/render.rs` prints `ProgramValue::Pointer(p)`
   in `trace_facts` mode using only `p.program_type()` and `self.pointer(p)`
   (its address), hiding the differing provenance.

Omitting `rewrite(ctx_id(Ctx::Top), 0);` and revealing
`ctx_is(Ctx::Top, ctx_id(Ctx::Top))` directly (as in the `Ctx::Child` arm)
verifies cleanly. This pattern arose while writing `ctx_node_is_self` in
`integrations/linux-rbtree/rbtree_rotate.click`.

## Acceptance criteria

- The reproduction above (`ctx_is_self` with `rewrite(ctx_id(Ctx::Top), 0);
  reveal(ctx_is(Ctx::Top, 0)); close();`) verifies cleanly, and its expanded
  proof passes `click audit expansion`.
- `TermRewrite` never constructs an unspellable mixed-provenance `Pointer` by
  rewriting only `.address` inside a `ProgramValue::Pointer` with an
  address-only equality across different bases.
- Every pointer term produced by `reveal` + `rewrite` on a pointer-returning
  pure Click function stays spellable under the raise-lower principle (in line
  with `design/pointer-model.md` Decision 2).
- When two `ProgramValue::Pointer` values with different provenance appear in
  a `--trace-proof` refusal, the trace renders their provenance difference so
  unequal kernel terms never print identically.
- Add a regression mdtest preserving the `ctx_id` / `ctx_is` pattern (a
  pointer-returning pure Click function returning null and a pointer, rewritten
  inside another pure Click function application).
