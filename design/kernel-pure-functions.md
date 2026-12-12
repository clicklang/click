# Kernel pure functions

Status: proposed 2026-12-02; direction agreed with the maintainer.

```text
Design check
- Part: Frontends (fast) lowers each definition once; Simple tactics (fast)
  instantiates its defining equation; Smart tactics (slow) is where the
  implicit closer evaluates and unfolds in kernel space.
- Why this part: lowering a definition and instantiating it are per-use
  constructions whose cost is the definition's size; choosing what to unfold
  or evaluate is search, so it stays in the slow part.
- Fast: instantiation substitutes kernel arguments into a body that was
  lowered once; its work is the body's size, never the facts', states' or
  program's. Scaling test: unfold one application while unrelated
  definitions, facts and recorded states grow (sizes 1, 10, 100), and while
  the body grows.
- Slow: evaluation runs under the closer's existing level budget
  (`MAX_GROUND_RECURSION_LEVELS`) and its "budget exhausted: N levels of `f`"
  note. Expansion writes one `reveal(f(args))` per level it kept, or
  `close()` for a level a decided guard selects. Explicit syntax: `unfold`
  already exists.
- Fact-stable: lowering a definition reads no facts; instantiation reads
  only the arguments.
- Failure: a level that does not decide its guard stops evaluation with the
  existing bounded note; `unfold` of a function with no definition keeps its
  "library primitive operation" refusal.
```

## The problem

Pure Click functions (`function f(...) -> T { body }`) exist only as
Surface definitions: `ClickFunctionDefinition` with a Syntax body. To the
kernel, `f(args)` is an uninterpreted application. It learns a defining
equation only when the Surface side substitutes the argument *syntax* into
the body *syntax*, elaborates and lowers the result, and admits it as a
checked fact.

So the implicit closer, and `unfold` itself, work on Syntax:

- `unfold` (`apply_function_unfold_in_state`) substitutes argument syntax
  into the body and guesses each argument's type from its spelling
  (`generics::syntactic_expression_type`) to decide conversions, such as
  the `uint8` view of a `char` array.
- The closer's evaluation of a call on constants
  (`try_ground_recursion_closure`, `pure_theorems::ground_recursion_level`)
  reads the goal's Syntax spelling, decides constants with
  `constant_integer` on syntax, selects `if` arms on syntax, and reads a
  string literal's bytes only when the syntax embeds the literal's pointer
  value.

Two spellings of one kernel goal can therefore succeed and fail
differently. Example: printf's former requirement
`literal_format(format, 0u64, n as int32)` at `printf("hi\n")`. Spelled as
`literal_format((lit as (uint8 *)), 0u64, 3)` the closer proves it. Spelled
from its source clause as `literal_format(lit, 0u64, (3u64 as int32))`,
which lowers to the identical kernel term, it does not: the cast is not a
syntactic constant, the literal's bytes are not in the syntax, and the
argument is substituted without its view
(`mdtests/a_string_literal_format_meets_printfs_literal_format.md`, kept
uncommitted until this lands).

This violates the Typed Surface pipeline (`design/typed-surface.md`):
elaboration does all inference, and everything after it works on typed
terms. It is also produce-then-check: each search candidate is built as
syntax, then elaborated and lowered to see whether it holds.

## The rule

The implicit closer decides in kernel space. Syntax is produced only by
expansion, from the steps the closer kept, by raising
(`docs/internals/raise-lower-principle.md`).

## Proposal

1. **Kernel definitions.** Each pure function's elaborated Surface body is
   lowered once, at definition time, to a kernel term over its parameters
   as kernel binders: machine and Integer parameters as values, algebraic
   parameters as algebraic terms, array parameters as array references
   whose memory point is the application's. The environment holds these
   by function identity next to the Surface definition. A library
   primitive has no body, as now.
2. **Kernel unfold.** Instantiating `f(args)` substitutes the kernel
   arguments into the lowered body. It constructs the defining equation
   `f(args) == body[args]` directly, valid by construction, with no
   re-elaboration, re-lowering or check of the result. Argument
   conversions, such as a signedness view of an array argument, are
   already in the kernel argument the call was lowered with.
3. **Kernel evaluation in the closer.** Evaluating a call on known values
   instantiates one level, decides its guards with the existing condition
   decision and memory resolution (literal byte reads already resolve
   there), and continues into the selected arm's recursive call, under the
   existing level budget.
4. **Raise only for expansion.** The closer records the levels it used.
   Expansion raises each as `reveal(f(args))` from the kernel application,
   using retained names and provenance, never by trying spellings.
   `reveal(f(args))` written by an author lowers `f(args)` and uses the
   same kernel instantiation.

## What goes away

- Argument-syntax substitution and `syntactic_expression_type` in
  `apply_function_unfold_in_state`.
- `ground_recursion_level`'s syntax substitution, `constant_integer`'s
  string-literal byte reading, and arm selection on syntax.
- The spelling dependence of call-requirement proofs, which lets
  string-literal arguments keep their real `char` type.

## Order of work

1. Lower definitions once and store the kernel bodies; nothing reads them
   yet. Check that every function in the corpus and library lowers.
2. Route `unfold` through kernel instantiation; its equation must equal
   today's on the existing mdtests.
3. Move the closer's evaluation to kernel instantiation and decisions.
4. Remove the syntax-side machinery listed above, and type string
   literals' pointees (the change that exposed this).

## Open questions

- Generic functions: instantiate per type arguments at first use, keyed by
  the instantiation, or lower generically over type parameters.
- Functions whose body depends on the call site's state beyond their array
  arguments' points, if any exist.
- Termination: `decreases` stays checked on the definition; evaluation's
  level budget only bounds search.
