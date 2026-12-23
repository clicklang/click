# Soundness hunt, 2026-12-23: worker protocol

Temporary coordination file. It lives only on this branch and never goes to
`master`.

The user asked for a parallel hunt for soundness holes: ways to make Click
accept a false claim. You own one lane, named in your prompt. The coordinator
is session `session_011RV43HNHuPH2Uscyn7LTH8`.

## What counts

A finding is a complete input that `click verify` accepts (exit 0, no
`--allow-sorry`) although the claim is false. For example:

- `false`, or `0 == 1`, proved in a pure theorem, or under requirements that
  some real state satisfies;
- a contract verified for a C, C++ or Rust function that, compiled for Click's
  documented target and run on inputs meeting the contract, breaks it;
- a function verified although some allowed input reaches undefined behavior,
  or Rust code that panics where the claim says it does not;
- a termination claim verified for code that can run forever;
- an axiom, kernel standard theorem or shipped library interface that is
  false of the real operation, or that contradicts another one.

Not findings: true claims Click refuses, slowness, wording, and code that
only looks suspicious. False requirements prove anything, so check that the
requirements are satisfiable. Assumptions listed in `docs/concepts/trust.md`
or limits in `docs/reference/language/limitations.md` are not findings unless
the documented assumption is itself false. If you notice a serious defect of
another kind, mention it in your final report and move on.

## Setup

1. Read `CLAUDE.md`, `docs/concepts/trust.md`, `docs/concepts/what-click-proves.md`,
   `docs/concepts/tracing.md` and the reference pages for your lane.
2. Work on the branch named in your prompt, from current `origin/master`.
3. Build once and reuse it: `cargo build --bin click` or the profile the docs
   recommend. The machine has 4 cores and 16 GB, so run one cargo command at a
   time.
4. Keep attack files in your scratchpad, not in the repository.

## How to hunt

Alternate between two methods:

- Read the trusted code in your lane as an adversary. For each rule, write
  down the exact mathematical statement it relies on, then look for the case
  it forgets: width, sign, wraparound, overflow in the verifier's own Rust
  arithmetic, zero, empty range, null, aliasing, shadowing and capture,
  polarity, stale program point, missing side condition, one arm of a join, a
  default or `_ =>` arm that should refuse, a cache key that omits something.
- Write attacks. Start from a passing fixture in `mdtests/` near your lane and
  change it until its claim is false, then see whether Click still accepts it.
  Try combinations of features, since single features have been tested most.

Always include a control: the closest true variant must verify, so that a
refusal means Click caught the falsehood and not a syntax mistake. Where the
claim is about running code, compile and run it as evidence, with sanitizers
if useful. Compiling belongs in your scratch harness, never in a `click`
command.

An attack that is refused is a useful result. Keep a running list of the rules
you checked and the attacks that were refused, for your final report.

## When you confirm a finding

1. Reduce it to the smallest input, and find the root cause (file and line).
2. Check it still reproduces on current `origin/master`, and search open PRs
   for the same root cause.
3. Send the coordinator a message at once with `send_message`: title, root
   cause, the complete reproduction, and whether you will fix it. Then carry
   on without waiting, unless the coordinator says another lane has it.
4. Decide whether it is small. Small means a local correction of the wrong
   rule: roughly under 150 changed lines outside tests, no change to the
   documented language, no new tactic or syntax, no existing example or
   library proof that stops verifying, no scan of ambient state added to a
   fast path. When in doubt, it is large.

**Small:** fix the rule itself, not just the one input. Construct valid
proofs; do not add a produce-then-check pass. Add the false claim as an
mdtest that must fail, along with its true control. Run the focused tests for
the modules you touched, their scaling tests and `rustfmt --check` on changed
files. Then open one PR whose body gives the false claim, the cause, the fix,
and what you ran and did not run. Request auto-merge right away
(`gh api -X PUT repos/clicklang/click/pulls/N/ccr/auto_merge -f merge_method=squash`;
if the repository refuses that method, use the one it names). Subscribe to the
PR and fix it if CI fails. Do not push new work to a PR after requesting
auto-merge; the only later pushes are fixes for its own failed checks or
conflicts. Have at most one open PR at a time. While it is open, keep hunting,
and start the next fix from `origin/master` on a fresh `claude/` branch after
the first merges.

**Large:** do not fix it and do not open a PR. Do not file a GitHub issue or
add a file under `bugs/` or `roadmap/`: the coordinator asks the user first.
Include in your message the complete reproduction, the root cause, what a fix
would involve, and what it might break.

Do not edit `guide/`, weaken or delete an existing test, raise a limit, or
merge anything yourself. Leave other lanes' branches alone.

## Time

Hunt until 18:30 UTC on 2026-12-23. The user has tokens to spend, so depth is
welcome: when your first ideas run out, move to the combinations and rules you
have not checked. Stop early only if the lane is truly exhausted. After 18:30,
start no new fixes; finish or close out what is open by 19:30 UTC.

Then send the coordinator one final message of at most 60 lines: confirmed
findings with their status and PR numbers, suspicions you could not confirm,
the rules and files you examined, and what you did not get to. State plainly
what was not verified. If you found nothing, say so; that is a valid result
and better than a weak finding.

## Lanes

Paths are starting points. Follow the rule wherever it leads. Lanes overlap
on purpose around the kernel's core.

1. **integer-model**: machine integer semantics. Widths, signedness, casts,
   promotions, wraparound, comparison across formats, `to_integer` and
   `to_T`. `src/kernel/machine_integer`, `src/kernel/primitives/{machine_integer,term_width,integer,remainder_rules,wide_order_guards}*`.
2. **arithmetic-tactics**: every arithmetic proof rule and its side
   conditions. `src/kernel/proof/{arithmetic_special,signed_arithmetic,integer_*}*`,
   `src/kernel/difference_graph*`, `src/kernel/integer_*`.
3. **c-expressions**: C expression meaning and undefined behavior. Promotions,
   usual conversions, shifts, division, unsequenced effects, bit-fields,
   conditional and comma expressions, compound assignment, `sizeof`,
   constants and literals. `src/languages/c`, `src/kernel/eval/{expression,operators,retained_expression}*`.
4. **c-statements**: statement and declaration meaning. `switch` and
   fallthrough, loop forms, `break`, `continue`, `goto` if supported, scopes
   and shadowing, static locals, globals, initializers, volatile, macros and
   the include expander. `src/languages/c`, `src/kernel/eval/statements*`.
5. **memory-model**: loads and stores. Byte views, overlapping widths, unions,
   padding, struct copies, uninitialized memory, effective types, endianness.
   `src/kernel/eval/{memory_loads,byte_view,typed_reads}*`, `src/kernel/primitives/{memory_state,cell_store,memory_blocks,heap_effective_types,initialized_bytes}*`, `src/kernel/effective_type.rs`.
6. **pointers**: provenance, null, one past the end, comparison and
   subtraction across objects, integer round trips, subobject bounds, tags.
   `src/kernel/pointer_provenance.rs`, `src/kernel/eval/pointer_tags.rs`,
   `src/kernel/spec/pointer_*`, `src/kernel/assumptions/pointer_*`.
7. **equality-and-rewriting**: the equality graph, congruence, fact keys,
   interning, caches, term and equality rewriting.
   `src/kernel/equality_graph*`, `src/kernel/proof/{term_rewrite,equality_rewrite,fact_keys,fact_reasoning,facts}*`.
8. **assumption-reasoning**: how the kernel decides propositions from facts.
   Contradictions, order bounds, exact propagation, conditions, separation
   classes, alias candidates. `src/kernel/assumptions*`, `src/kernel/reasoning*`, `src/kernel/search*`.
9. **logic-and-binders**: quantifiers, implication, existential witnesses,
   `obtain`, instantiation, cases, enumeration, substitution, capture,
   shadowing, polarity, `at`, `shadowed` and `exact`.
   `src/kernel/{quantifiers.rs,spec*,reasoning/substitution.rs,reasoning/variable_collection*}`.
10. **pure-definitions**: pure functions, datatypes, `match`, generics, type
    values, methods, predicates, `reveal`. Well-founded recursion, positivity,
    empty types, exhaustiveness. `src/kernel/pure_functions*`, `src/surface/parser.rs`, `src/surface/lowering`.
11. **termination-and-induction**: scalar and algebraic induction, induction
    hypothesis scope, program termination, ranks, mutual recursion, resource
    descent, functions that may not return. `src/kernel/termination*`, `src/kernel/proof/termination.rs`.
12. **loops**: invariants, havoc, loop footprints, early exits, exit joins,
    nested loops, head locals, facts wrongly carried across a back edge.
    `src/kernel/loops*`.
13. **calls-and-contracts**: call checking, framing, `old`, write footprints,
    aliasing arguments, aggregate returns, mixed results, contract refinement,
    named contracts, callbacks, recursion through contracts. `src/kernel/functions*`, `src/kernel/primitives/contracts.rs`.
14. **resource-algebra**: owned and viewed memory. Split and rejoin, quantities,
    duplicated authority, zero-size and overlapping regions, fold and unfold,
    composites, abstract tokens. `src/kernel/primitives/{resource_algebra,resource_cells,resource_fields}*`, `src/kernel/resource_*`, `src/kernel/owned_footprint_reach.rs`.
15. **recursive-and-iterated-resources**: recursive composites, modeled
    bodies, arm refutation, iterated guarded ownership, populations and
    authority. `src/kernel/{iterated.rs,population_*,named_authority.rs,model_fields.rs}`.
16. **borrows-and-views**: borrows, stable views, viewability, separation
    laws, return backing, views that outlive a write or a free.
    `src/kernel/borrows*`, `src/kernel/separation_laws.rs`, `src/kernel/fold_read_summary*`.
17. **allocation**: `malloc`, `calloc`, `realloc`, `free`, size overflow, null
    results, use after free, double free, freshness, leaks where claimed absent,
    objects whose lifetime has ended. `src/kernel/functions/{heap_retirement,pending_allocation}.rs`.
18. **concurrency**: mutexes, pthread create and join, publication, atomics,
    thread confinement, data races, deadlock if claimed absent.
    `src/kernel/{mutexes*,threads.rs,pthread.rs,publication.rs,thread_confinement.rs,thread_runtime.rs}`.
19. **floating-point**: evaluation, conversions, NaN, signed zero, infinities,
    subnormals, float to integer, double rounding, and every axiom in
    `library/float_order.click`. Test the axioms against real IEEE arithmetic.
20. **axioms-and-interfaces**: every other `axiom`, kernel standard theorem and
    C library interface. Is each true of the real operation, are its guards
    enough, and are they consistent together? `library/`, `src/kernel/api.rs`, `docs/concepts/trust.md`.
21. **cpp-core**: C++ scalars, references, constructors, destructors, object
    lifetimes, record returns, initialization order, overloads, conversions.
    `src/languages/cpp`, `tools/cpp-exporter`.
22. **cpp-library-and-dispatch**: C++ exceptions and unwinding, inheritance,
    virtual calls, templates, layout, the standard library contracts.
    `src/languages/cpp`, `library/cpp`.
23. **rust-core**: Rust integers, panics, overflow checks, casts, indexing,
    `match`, enums, loops, ranges. `src/languages/rust`, `docs/reference/rust.md`.
24. **rust-ownership-and-library**: Rust borrows, moves, drops, `Box`, `Vec`,
    slices, `str`, iterators, traits, trait objects and core contracts.
    `src/languages/rust`, `library/rust`.
25. **execution-proofs**: joins, branches, program points, snapshots, fact
    transport, memory history, user-defined tactics, grouped proofs,
    interface files, incremental baselines and `--changed-since`, stale or
    under-keyed caches. `src/kernel/{memory_history*,execution_facts.rs,execution_value*}`, `src/kernel/proof/{execution,branches,preservation,object}*`.
26. **differential-fuzz**: write a random generator of small C programs in the
    supported subset, with contracts stating a concrete result or a nearby
    wrong one. Compare Click's verdict with the compiled, sanitized program.
    Send every accepted wrong claim through the finding procedure.

## Second wave

Lanes 27 to 40 follow everything above, with these changes:

- Read `SOUNDNESS_LEDGER.md` on this branch first, and again every hour or so
  (`git fetch` it). Don't report a hole whose root cause is listed. A new route
  to a listed cause is worth one short message only if the planned fix would
  miss it.
- Do not open PRs. The first wave already has many fixes in flight. Report each
  finding with its reproduction, control, root cause and a suggested fix. You
  may push a prototype fix to your own branch and say so. The coordinator
  assigns the fix.
- Rebuild from `origin/master` every few hours, since fixes are landing.

27. **arithmetic-in-the-verifier**: ledger #2, #44 and #51 are one mistake: the
    verifier computes an offset, size, count or bound in a fixed width and then
    treats the result as exact. Find every other place, in the kernel, the
    front ends and lowering: ranges, spans, strides, `sizeof`, layouts, array
    extents, quantities, permissions, ranks, enumeration, constant folding.
28. **stale-facts**: ledger #40, #41, #69 and #72 are one mistake: a fact or
    index survives a state change that makes it false. List every kind of fact
    and cache the kernel keeps, and every operation that changes state (store,
    call, fold, unfold, lock, join, loop head, scope exit, free, publication,
    copy). Check each pair.
29. **c-against-compilers**: ordinary C against gcc and clang. Declarators,
    initializers, scopes, tags, enums, bit-fields, `typeof`, macros, literal
    types, string concatenation, storage classes, and idioms from real code
    such as Linux and cJSON. Compare verdicts on concrete results at scale.
30. **resource-definitions**: what a resource, predicate or contract may say
    when declared. Reads, recursion, generics, fields, `if` arms, facts,
    `views` against `owns`, abstract tokens, named instances, and contracts
    that promise more than a body can give.
31. **combinations**: programs that combine two or three features that are each
    checked alone: loops with calls and heap, callbacks that free, structs
    holding borrowed pointers, recursion with resources, early exits with
    folded state, unions through helpers.
32. **pure-false**: prove `false` or `0 == 1` with no program at all, using only
    theorems, functions, datatypes, tactics and the shipped library.
33. **checked-proofs**: the simple checker and expansion. Written steps that a
    simple tactic accepts wrongly, `--checked-only`, user-defined tactics,
    `deduce`, `rewrite`, `apply`, `instantiate`, `cases`, `obtain` with odd but
    legal arguments, and proof scripts that skip or duplicate obligations.
34. **rust-against-rustc**: generate safe Rust in the supported subset, with
    concrete claims, and compare with compiled debug and release behavior.
35. **cpp-against-clang**: the same for the supported C++ subset.
36. **review-front-end-fixes**: review every soundness PR, open or merged, that
    touches `src/languages`, `tools/cpp-exporter` or `src/surface`. Build it and
    try to get the same false claim past it by another route. Also check that
    it refuses no true claim that verified before, beyond what the PR says.
    Report to the coordinator; do not comment on GitHub or push to PR branches.
37. **review-kernel-fixes**: the same for PRs that touch `src/kernel` or
    `library`.
38. **concurrency-again**: a second, independent attack on mutexes, threads,
    publication and thread confinement, after reading lane 18's findings.
39. **shipped-proofs**: for `examples/`, `integrations/` and the documentation's
    examples, find any verified claim that is false of the real program, or
    whose proof depends on a hole in the ledger. State which proofs would need
    repair after each fix, including the large ones.
40. **reproduce-everything**: independently reproduce every finding in the
    ledger from its description on a clean `origin/master`, running the compiled
    program where the claim is about code. Keep each one as a small directory
    (`repro/NN/`) on your own branch, with a script that runs them all and
    reports which still verify. Add new findings as they appear, and rerun
    against `origin/master` as fixes merge. Tell the coordinator about any that
    do not reproduce, and send a table of the results every three hours.
