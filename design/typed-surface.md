# Typed Surface

Status: proposed 2026-11-25; direction agreed with the maintainer.

## Pipeline

Click turns proof text into kernel terms in three steps, each producing its
own Rust type:

| Step | From | To | Does |
|---|---|---|---|
| parse | text | **Syntax** | builds the tree as written; nothing is inferred |
| elaborate | Syntax | **Surface** | resolves names, infers every type and kind, fills in what the text leaves implicit, and checks; an ill-typed proof is one that fails to elaborate |
| lower | Surface | **Kernel** | resolves Surface names to kernel identities and builds the efficient form; infers nothing |

Going back:

| Step | From | To | Does |
|---|---|---|---|
| raise | Kernel | Surface | transcribes every kernel distinction and adds spellings from retained names and provenance |
| print | Surface | text | may leave out what elaboration would infer back, such as a cast or a `to_integer`; when unsure it prints the explicit form |

## Data flows one way

```
Syntax --elaborate (declarations in scope)--> Surface --lower (state at the position)--> Kernel --> proving
```

Each stage is computed once, before the stage that consumes it, and each
reads only its input and what that input legitimately depends on:

- Elaboration reads Syntax and the declarations in scope: the function's
  parameters, result and globals, the locals in scope at the clause's
  position, and Click's own definitions and binders. It never reads kernel
  state.
- Lowering reads Surface and the program state at the clause's position. It
  never reads Syntax and never decides a type.
- Proof code receives Kernel terms. It may have a clause lowered when its step
  is reached, since lowering resolves names against that step's state, but it
  never elaborates, never inspects Syntax or Surface, and never carries a
  typing context. Raising a proof back to Surface, for expansion or
  diagnostics, is a separate path out of the kernel.

A decision is made at the earliest stage whose inputs it needs, and later
stages read the result. When a decision is found in the wrong stage, move the
decision up to where its inputs are; never move its inputs down to where the
decision happens to be. Signs that a change is going the wrong way:

- it grows with the number of call paths rather than the number of constructs;
- code that should not care starts carrying something new, such as proof or
  resource code taking a typing scope;
- it makes two answers agree at the point of use instead of computing the
  right answer once, upstream.

The directory `src/surface` is older than this design and is named for the
surface language, not for the Surface layer: it holds the parser, lowering,
contract checking and the proof engine. Only `typed_surface.rs` and parts of
lowering are the Surface layer.

## The rule: inference reads context, lowering is compositional

Type inference depends on syntactic context. What `1` or `a - 1` means
depends on what surrounds it: the other operand of a comparison, the parameter
it is passed to, the declarations in the file. It cannot be decided one node at
a time, so it happens in elaboration, which sees the whole file.

Lowering is compositional. A node's kernel term is built from the node itself,
its children's kernel terms, and the program state it is lowered at, and from
nothing else: not its parent, not its siblings, not which function reached it.
The program state is resolution, not inference: `p->x` lowers to the read at
the address and memory version that state gives it, the same answer for the
same node at the same point.

This gives a test for the code. Lowering code that looks at a node's parent or
siblings, or behaves differently depending on its caller, is doing type
inference in the wrong place. The migration moves each such decision into
elaboration and records it in the Surface node.

## Every operation has its type

`int32` and `Integer` are different types, and a term's meaning includes the
type each operation works at and where each conversion happens. An int32
`a + b` wraps; an Integer `a + b` does not. `x == y` at int32 and
`to_integer(x) == to_integer(y)` hold in the same states but are different
terms, and a substitution or a tactic that works on one need not work on the
other: they are mathematically equal but not tactically interchangeable.

So Surface records every operation's type and every conversion as a node,
elaboration fills them from context, and lowering builds exactly that term.
The e-graph depends on it: congruence is sound only when each node names one
exact operation, and an equality class holds terms of one type, connected to
another type only through explicit conversions. An equivalence across types
is proved by checking, never applied by lowering.

Today the kernel's logical lowering breaks this for machine comparisons over a
compound operand: a spec's int32 `a + b == c` becomes
`IntegerEqual(observe(a + b), observe(c))`
(`condition_for_operand_views_in` in `src/kernel/machine_integer/comparison.rs`),
while the same C condition is `Compare { Int32, a + b, c }`. The raiser's
int32 and uint32 casts (`synthesize_int32_operand`,
`synthesize_uint32_operand`, `is_signed_variable_arithmetic32`) exist to steer
lowering back to the machine comparison. Fixing lowering removes them.

## The representations

- **Syntax** is the proof as written: structure, names and literals as
  written, point selectors and resource clauses as written, and source
  locations. It holds no types, no resolved meanings and no kernel values.
- **Surface** is fully typed. Every semantic distinction the kernel makes is a
  required field: a comparison is native at a format, Integer, pointer,
  address, algebraic, Bool or float; an operation is machine at a format or
  Integer (`Subtract { kind: Machine(Int32) | Integer, left, right }`); a
  literal has its type; a name says what it binds; a generic call names its
  instance. Each operation has one form. Program expressions are Surface
  forms shared by C, C++ and Rust. Surface holds no internal identities and no
  kernel values: it names things as source does (`foo`, `p->rb_left`,
  `old(x)`, `statement(2).exit`), and need not be efficient.
- **Kernel** is the compact form for checking: variables, addresses, memory
  states, interned subterms. It holds no strings.

Both are fully typed. The difference is that Surface is relative and Kernel
is resolved. A Surface term names things as the proof writes them, and means
something only given its context: the declarations in scope and the state at
its position. A Kernel term is the same meaning with every name resolved to
what it denotes there: `x` is a particular binding read at a particular state
point, `old(..)` is the entry point, a binder is a variable, and pointer
arithmetic is a byte offset on a known block. Lowering may also add what the
text leaves implicit, such as obligations, side facts and the memory reads
behind a C expression. Identities follow from resolution; interning and
sharing are the efficiency built on top. In short, Surface plus its context
is Kernel: lowering resolves a Surface term against its context, and raising
recovers the names from the identities' retained provenance.

Surface to Kernel is many to one: `old(x)` and `at(function.entry, x)` lower
to the same term. Kernel to Surface must never be: two kernel terms that
differ, such as a native and an Integer comparison, never share a Surface
term. The [raise-lower principle](../docs/internals/raise-lower-principle.md)
is then about Kernel and Surface alone: raising transcribes, and lowering
reads what Surface says.

## Current state

Click's trees today, `SurfaceProposition` (19 variants) and `SurfaceTerm` (48
variants, with 10 more in `ResourceSubject`), are what the parser produces and
what lowering reads. They are Syntax with extras mixed in:

- They leave these distinctions implicit:
  1. comparison kind (`SurfaceProposition::Comparison { left, operator, right }`);
  2. arithmetic kind and format (`SurfaceTerm::Subtract(left, right)` and its
     siblings);
  3. literal type (`SurfaceTerm::IntegerLiteral(String)`);
  4. which binding a bare name means (`SurfaceTerm::Binding`);
  5. a generic call's instance.
- They embed the kernel's own program-expression type,
  `SurfaceTerm::ProgramExpression(ProgramExpression)`, with 42 variants of its
  own. An operation therefore has two spellings, such as `SurfaceTerm::Subtract`
  and `ProgramExpression::Subtract`, which lowering treats differently, and
  Surface holds kernel values (`ProgramExpression::Value` carries
  `OldMachineTerm`s; `Field` and `CUnary` keep a `lowered` kernel form).
  `ProgramExpression` serves C, C++ and Rust alike; names such as `QualifiedC`
  and comments calling it a C fragment date from when Click verified only C.
- Inference runs twice. Validation (`src/surface/validation/`) infers types to
  check the tree and mostly discards them; declaration expansion keeps some,
  such as method resolution (`design/typed-method-resolution.md`). Lowering
  (`src/surface/lowering/annotations.rs`) infers them again from context, with
  `contract_expression_is_integer`, `contract_expression_click_type`,
  `contract_expression_is_algebraic`, `enum_program_value_type` and
  `contract_pointer_element_type`, and by which lowering function a caller
  uses (`lower_contract_expression_to_spec` makes `Subtract` machine
  subtraction, `lower_contract_integer_to_spec` makes it Integer
  subtraction). Lowering is not compositional.
- The parser does some type-driven work as it reads: struct types, typedefs
  and parameter types.
- Because the kind is settled only inside lowering, the raiser must choose text
  that lowering will reinterpret as the kind it started from. It does so with
  special cases in `src/surface/proof/surface_synthesis.rs` (`spells_integer`,
  `machine_spelling_lowers_to_integer`, `is_signed_variable_arithmetic32`, the
  `uint32` arithmetic cast, `integer_observation_comparison`'s ascription).
  Each covers cases seen so far; together they cannot be complete.
- "Elaboration" currently names the Surface-to-kernel bridge
  (`SpecElaborationContext`), which this design calls lowering.

The old names `ClickProposition` and `ContractExpression`, aliases of
`SurfaceProposition` and `SurfaceTerm`, were removed with this design.

## Migration

Today's trees become Syntax. The typed Surface is designed fresh, small, and
built up one construct at a time. Each stage is its own pull request and leaves
every test passing.

The migration reorganizes where decisions are made; it does not change what
they decide. Each step keeps the verifier's behavior: the same proofs pass, the
same kernel terms are produced, the same text is printed. A behavior change
joins a step only when today's behavior cannot be expressed in the new model,
and the step then names it. Where today's behavior is merely awkward, Surface
describes it as it is and the awkwardness is recorded for separate work. For
example, the kernel lowers a written int32 comparison over a compound operand
to an Integer comparison of observations
([Every operation has its type](#every-operation-has-its-type)); Surface
records that comparison's kind as elaboration chooses it today, and the
raiser's casts stay until that lowering is changed on its own.

1. **Name Syntax.** Rename today's `SurfaceProposition` and `SurfaceTerm` to
   `SyntaxProposition` and `SyntaxTerm`. A mechanical rename with no behavior
   change.
2. **Introduce Surface with comparisons and arithmetic.** Add the typed
   `SurfaceProposition` and `SurfaceTerm`, with required comparison and
   arithmetic kinds. While other constructs are not yet migrated, Surface
   carries them as a transitional `Untyped(SyntaxTerm)` node that lowering
   handles the old way. Elaboration produces Surface from Syntax; lowering reads
   the typed kinds and stops inferring them; the raiser fills them from the
   kernel term, and its guessing special cases for them are deleted.
3. **Program expressions.** Surface forms for program operations, shared by C,
   C++ and Rust, replacing the embedded kernel `ProgramExpression` and the
   `lowered` copies; Surface stops holding kernel values. Retire the C-only
   names.
4. **Literals.**
5. **Names:** a bare name says what it binds.
6. **Generic instances.**
7. **Finish.** Remove `Untyped`. Merge validation into elaboration and delete
   lowering's inference functions; lowering takes only Surface and is
   compositional. Rename `SpecElaborationContext`.

## Stage 2 shapes

Surface records the kind the kernel distinguishes, using the kernel's own
format enums:

```rust
pub enum ComparisonKind {
    Machine(MachineIntegerType), // KernelTermNode::BoolCompare at a format
    Integer,                     // IntegerLessThan .. IntegerNotEqual
    Pointer,                     // PointerEqual
    Address,                     // AddressEqual: address(p) == address(q)
    Algebraic,                   // AlgebraicEqual
    Bool,                        // BoolEqual
    Float(KernelFloatType),      // Float32, Float64
}

pub enum ArithmeticKind {
    Machine(MachineIntegerType), // OldMachineTerm::Binary at a format
    Integer,                     // IntegerTerm::Add, Subtract, ...
}

SurfaceProposition::Comparison { kind: ComparisonKind, left, operator, right }
SurfaceTerm::Binary { op, kind: ArithmeticKind, left, right }
SurfaceTerm::Negate { kind: ArithmeticKind, operand }
SurfaceTerm::Untyped(SyntaxTerm) // transitional, until every construct is typed
```

Bitwise operators and shifts exist only on machine words, so their kind is
always `Machine(format)`. A 32-bit equality is one kernel fact at either
signedness (rule K6); `Machine(Int32)` and `Machine(UInt32)` equalities lower
to the same term, which Surface-to-Kernel's many-to-one direction allows.

- **Elaborate** fills each kind with the rules lowering uses today, moved, not
  changed, so behavior stays the same: the expected-type rules of
  `docs/reference/language/index.md`, with operand types from the typing
  environment.
- **Lower** reads the kind: a `Machine` comparison or operation lowers its
  operands as machine words at that format, an `Integer` one as Integers. No
  operand inspection, no caller-dependent path.
- **Raise** copies the kind from the kernel term: `KernelTermNode::BoolCompare
  { format, .. }` gives `Machine(format)`, `IntegerEqual` gives `Integer`,
  `OldMachineTerm::Binary { format, .. }` gives `Machine(format)`, an
  `IntegerTerm` operation gives `Integer`.
- **Print** writes `to_integer(...)` or a cast exactly where the kind differs
  from what elaborating the bare text would infer. It asks the one function
  elaboration uses for that inference, so printing and elaboration cannot
  disagree.

## Stage 2 progress

Comparisons are typed first. `src/surface/typed_surface.rs` holds
`SurfaceProposition::Comparison { kind, left, operator, right }` with
`ComparisonKind::{Native, Integer, Algebraic, Sequence}`; operands are still
`SurfaceTerm::Untyped`. `elaborate_comparison`
(`src/surface/lowering/annotations/comparison_elaboration.rs`) chooses the
kind, with the rules lowering used, and also expands a struct equality into
its fields' equalities; `lower_surface_proposition` reads the kind and
inspects no operand.

`Native` stands for the shapes listed above as `Machine(format)`, `Pointer`,
`Address`, `Bool` and `Float`. Which of these a native comparison is, and its
format, is the C type of its operands, built bottom-up from them; that is
compositional, so lowering may compute it. It becomes a recorded field once
program expressions are typed Surface (stage 3). The kind elaboration records
now is the top-down decision: whether a written comparison is native, Integer,
algebraic or sequence, which depends on both operands at once.

Elaboration is being separated from the lowerer so that it can run with no
kernel. It reads outer names through the `TypeScope` trait
(`annotations/typing_environment.rs`), declared C types through
`Declarations` (`annotations/declarations.rs`), and does type synthesis
(`contract_expression_click_type`, the enum and pointer element types) on an
`Elaborator` (`annotations/elaborator.rs`), which holds only declarations,
specification definitions and recorded states. The lowerer delegates those
queries to it. Comparison elaboration (`elaborate_proposition`,
`elaborate_comparison` and the native operand forms) also runs on the
`Elaborator`, reading names through a `TypingEnvironment`, and asks lowering
nothing: the `LoweringQueries` bridge is gone. The untyped-pointer refusal,
pointer element widths, call argument types and generic instantiation all run
on the `Elaborator`, over the declared C types, the typing environment and
the recorded region results. Two kinds of answer still come from the lowering
context through `TypeScope`, transitionally, until the declaration scope
records them: what a name's pointer steps by when only its bound value says,
a struct pointer's object class (`bound_pointer_element`, a `PointerElement`
type rather than a value); and the scope at another program point for
`old(..)` and `at(..)` (`at_entry`, `at_point`), which the lowering context
builds as it always has. A generic instantiation's type-inference failure,
which lowering reads to classify an error, is handed back to the lowerer by
`with_elaborator`.

`annotations/elaboration_tests.rs` elaborates comparisons from declared types
alone, with no lowerer and no kernel state: Click binders declared in a
`TypingEnvironment` over `NoOuterNames`, and C parameters and their pointer
elements in the declarations.

A function contract's clauses can be elaborated from the function's
declarations alone. `Declarations::of_function` holds its parameters, result,
pointer elements and global and static objects (`GlobalDeclarations`), and no
entry state: a global's type, and a name's type at entry, come from the
declarations. `Elaborator::of_function` builds an `Elaborator` from them with
no lowerer. Debug builds check, for every clause `function_contract_summary`
lowers, that this elaboration equals the one its lowering context gives
(`check_contract_elaboration`).

`Elaborator::elaborate_clause` elaborates a whole clause, binder bodies
included: `forall` and `exists` become `SurfaceProposition::Quantified` and
the range forms `SurfaceProposition::Range`, each body elaborated with its
binder declared in the `TypingEnvironment`, at its declared type or, for a
range item, the type its endpoints give it (`range_bounds_are_uint64`). A
range carries its endpoints as native terms, and lowering ranges over the
item type elaboration chose (`lower_range_binder`, shared with the Syntax
lowering) instead of choosing it again. Debug
builds check at every binder lowering binds that elaborating the body with
the binder declared refines the Surface its lowered body context gives
(`check_binder_body_elaboration`): the declared binder may type what the
lowered context leaves `Untyped`, such as a read through a pointer binder
at its declared pointee, and where both type a node they agree.

Function contracts are elaborated before they are lowered. For each
requires, ensures and exceptional ensures clause, `function_contract_summary`
elaborates the clause once with `Elaborator::of_function` and
`elaborate_clause`, from the function's declarations alone, and lowers the
stored Surface: a binder form binds as before and lowers the body
elaboration gave it (`lower_elaborated_binder`), so no part of a contract
clause is elaborated inside lowering. The type-inference failure the
elaboration recorded is handed to lowering where in-place elaboration would
have left it. Debug builds check, at each clause and each binder body, that
the stored Surface is what elaborating that Syntax where it is lowered gives
(`check_stored_elaboration`). A function's requirement, lowered at its entry
or as a contract guard (`elaborate_requirement_proposition`), is elaborated
the same way: once, before it is lowered, from the function's declarations
alone. Those are the parameters and global declarations its own
`ParameterBinding` carries (`ParameterBinding::globals`), with no state.

The debug checks that compare a clause's elaboration from declarations with
its elaboration in the lowering context require the first to refine the
second (`SurfaceProposition::refines`): where both type a construct they
agree, and the declarations may type what the lowering context, knowing
less, leaves `Untyped`, such as a generic call whose type arguments follow
from argument types only the declarations give. For such a construct the
check does not show that the typed lowering is the Syntax lowering's; the
test suites do.

Every other clause lowered from Syntax, proof clauses, loop invariants and
statement annotations among them, is elaborated whole before any of it is
lowered: `click_proposition_to_spec_proposition` elaborates the clause with
`elaborate_clause` and lowers the stored Surface, and binder bodies lower
from theirs. Its scope is the lowerer's declarations and the Click names
its context binds (`DeclaredScope::of_context`), as a function contract
clause's is, and never the values lowering bound to its names. Lowering
still answers its own typing queries on `Untyped` parts from the lowering
context, and those answers go when every construct is typed in Surface.
A native or Integer operand's state references are typed: `old(e)` and `at(p, e)`
elaborate to `SurfaceTerm::Old` and `SurfaceTerm::At`, with the operand
typed in that point's scope, keeping the clause's binders. Where the point
has no scope of its own, the operand is typed in the current one, since its
names' types do not depend on the point. Lowering resolves the point
(`native_point_scope`, `integer_point_scope`) and lowers the operand's
Surface there. An `at(p, P)` proposition elaborates to `SurfaceProposition::At`,
its body elaborated by `elaborate_clause` in that point's scope by the same
rule, and lowering lowers the body's Surface in the point's context
(`proposition_point_scope`) instead of elaborating it again there.
A native operand's `a[i]`, for a C name `a` whose declaration gives its
element type (a pointer or array the function, a global or a static
declares), elaborates to `SurfaceTerm::Element` with that element type.
So does `old(a)[i]` and `at(p, a)[i]`, whose array (`SurfaceArray`) is the
name read at that state, while the index is read in the current one, and
`(a + k)[i]` and `(a - k)[i]`, whose array is the name moved by `k` whole
elements (`SurfaceArray::Step`), its offset typed where the array is read.
A native operand's `*p`, which the front end resolved as a load of a known
type, elaborates to `SurfaceTerm::Dereference`: the pointer a native operand, read
at that type in the current state. A load the front end left untyped
elaborates to the same form at its pointer's pointee type, which elaboration
chooses (`pointee_element_type`) and lowering also asks for `p[i]`. Where no
pointee type is known, or the access is refused, it stays `Untyped`, and
lowering refuses it or reads it at the placeholder as before.
A lambda application, and a `let` of a lambda or a `Prop` value, is reduced
first in every position, as lowering reduced it (`lambdas::reduce_head`),
and its reduction elaborated there; one whose reduction fails stays
`Untyped`, so lowering refuses it as before.
A sequence comparison's operands are sequence Surface terms
(`sequence_surface_term`): a literal of native elements
(`SurfaceTerm::SequenceLiteral`), a concatenation (`SequenceConcat`), or a
sequence read through `old` or `at`, elaborated in that state's scope. In
`x in s` the element is a native term and `s` a sequence term. Lowering
reads them as the Syntax lowering does; any other operand stays `Untyped`.
A predicate call of a `Prop` function elaborates to its specialized body, as
a proposition value; `held(m)`, `little_endian()` and `same_allocation(a, b)`
elaborate to `SurfaceProposition::MutexHeld`, `LittleEndian` and
`SameAllocation` over native operands. A contract predicate elaborates to
`SurfaceProposition::ContractPredicate`: a written function resolved to its
execution's address at the contract's signature type
(`SurfaceContractFunction`), or any other native function pointer, and its
value parameters' native arguments. A user predicate whose parameters are
all C values elaborates to `SurfaceProposition::UserPredicate`, instantiated
for its arguments: each an array reference, viewed as the parameter's own
elements when its elements are of the other signedness, or a native value.
A user predicate with an algebraic parameter, which lowering inlines,
elaborates to `SurfaceProposition::InlinedPredicate`: its arguments, each an
algebraic value, an array reference read as written, or a native value, and
its body elaborated in `PredicateScope`, the scope of its parameters alone
at their declared types, as lowering binds nothing else for it. Lowering
binds the parameters to the lowered arguments and lowers that body; in debug
builds it checks that the body refines the body's elaboration from those
bound values. A predicate with a parameter lowering refuses, and a call
lowering refuses, stay `Untyped`. A termination atom in
a `termination by` proof elaborates to `SurfaceProposition::TerminationAtom`,
resolved in the proof's termination scope to the predicate it names.
`separate(a, b)`, `contains(a, b)` and `viewable(r)` elaborate to
`SurfaceProposition::Separate`, `Contains` and `ResourceViewable` over
`SurfaceResource` subjects: `at(p, r)` elaborated in that point's scope, a
star, `emp`, an instance, a footprint, a parameter or a captured resource as
written, a declared resource over native arguments, and a saved range over
native terms at its pointer's declared element width. A segment, or a saved
range whose width lowering learns only from its lowered base, leaves the
proposition `Untyped`. Lowering reads each subject as the Syntax lowering
does, through the helpers both share.
A floating-point classification of a native operand elaborates to
`SurfaceProposition::FloatClassification`, and `is_a<class>(p)` of a native
pointer to `SurfaceProposition::IsA`; lowering builds the classification and
the type-evidence predicate as before.
A native application lowering inlines, because it passes a callback or
returns a proposition, and is no slice operation, elaborates to
`SurfaceTerm::Specialized`, its body a native term.
A slice operation lowering reads before any other call elaborates to its
slice form at the definition lowering instantiates: a string or slice's
length or data pointer (`SurfaceTerm::SliceLength`, `SliceData`), a slice
retyped between `Str` and `Slice<uint8>` (`SliceCast`), a slice from raw
parts (`SliceFromRawParts`), and a subslice, or a subslice's component,
under the bounds it owes (`Requires`). A call lowering refuses stays
`Untyped`.
A chain `b + 1 + 2 + ...` of literal addends on a base with no pointer
element elaborates to `SurfaceTerm::AddChain`, the base and its addends in
source order, which lowering builds iteratively as native additions, as the
Syntax lowering does, so a long chain needs no deep stack.
A native `match` that an Integer `match` would type elaborates to
`SurfaceTerm::NativeMatch`: each arm's body a native term elaborated with its
bindings at its variant's field types, and, per arm, whether its body is
written as a leaf (a literal, a name or a value). Lowering reads it as the
Syntax lowering does: a constructor scrutinee selects its arm when some arm
is no leaf, and otherwise unless every lowered arm is a pure `int32`; this
selection reads the lowered scrutinee, a rewrite of the kernel term.
A native `if c { a } else { b }` elaborates to `SurfaceTerm::NativeIf`: the
condition a clause where the term is, and native branches.
A negated literal `-n` elaborates to `SurfaceTerm::Negate` over the literal
as written, in Integer and in native position; lowering reads it as the
Syntax lowering does, as the Integer literal `-n`, or, natively, as the
`int32` constant when `n` is at most 2^31.
A typed read the front end built (`SyntaxTerm::MemoryLoad`) elaborates to
`SurfaceTerm::Read`, its pointer a native operand, keeping the read's
`volatile` and `pointee_constant` as written. An Integer operand's
`(e : Integer)` elaborates to `SurfaceTerm::IntegerContext` over the
Integer `e`.
An Integer operand's `to_integer(e)` elaborates to `SurfaceTerm::ToInteger`:
an Integer `e` is its own value, and a native one (`native_operand`) the
machine integer it reads, as lowering decided from typing. An algebraic `e`,
such as a natural number, stays `Untyped`, so lowering converts it.
An Integer operand's `let` elaborates to `SurfaceTerm::IntegerLet`: an
Integer-typed `let` binds an Integer value, and a `let` of a C value at a
type known here binds that native value, for an Integer body elaborated
with the name at the value's type.
An Integer `match` over a scrutinee of a known algebraic type, with one arm
per variant each binding one name per field, elaborates to
`SurfaceTerm::IntegerMatch`: the scrutinee an algebraic term, and each
arm's body an Integer elaborated with its bindings at its variant's field
types. Lowering binds each arm's names to the variant's fields
(`symbolic_match_scope`) as the Syntax lowering did. A match lowering
refuses, or one whose scrutinee's type is not known here, stays `Untyped`.
An Integer `if c { a } else { b }` elaborates to `SurfaceTerm::IntegerIf`:
the condition elaborated as a clause where the term is, and owned, since a
term owns its parts, and Integer branches.
`truncating_quotient(a, b)` and `truncating_remainder(a, b)` elaborate to
`SurfaceTerm::Truncating` over Integer operands; lowering folds a constant
nonzero divisor as the Syntax lowering does (`integer_truncation`).
An Integer application of a Click function, one declared, returning an
Integer at this call, with no callback parameter and one argument per
parameter, elaborates to `SurfaceTerm::Apply`, holding the definition
elaboration instantiated for its arguments; lowering applies that
definition instead of inferring its type arguments again. Each argument is a
`SurfaceArgument`, typed by its parameter: an Integer, an algebraic term, the
null pointer constant at a pointer parameter, an array reference at an
array-reference parameter (`SurfaceArgument::ArrayRef`), or a native operand at another
C-valued parameter, which lowering converts to the parameter's type
(`native_parameter_argument`, shared with the Syntax lowering). An array
reference (`SurfaceArrayRef`, `surface_array_ref`) is decided from types, not
by trying lowerings: a name at its pointee, `old` and `at` in that state's
scope, `a + k` and `k + a` a step of whichever operand is an array (the left
one first), `a - k` a backward step, a call at its result's pointee, and any
other pointer at its pointee; it is viewed as the parameter's own element
pointer when its elements are of the other signedness. An argument with no
such form here stays as written, and lowering reads it at its parameter's type
(`lower_click_function_argument_to_spec`). Lowering builds the application
(`integer_function_application`). A generic function whose type arguments
do not follow from its arguments stays `Untyped`.
An Integer application lowering inlines, of a function that takes a
callback or returns a proposition, elaborates to `SurfaceTerm::Specialized`:
elaboration specializes the call (`lambdas::specialize_call`) at the
definition instantiated for its arguments and elaborates the body as an
Integer operand, which lowering lowers where the call is. A call whose
instantiation or specialization fails stays `Untyped`, so lowering reports
it.
A native operand's `to_int32(n)`, and each conversion to a machine integer
type, elaborates to `SurfaceTerm::ToMachine` over an Integer operand.
A native operand's application of a Click function returning a C value,
one declared and not generic, taking no callback, not returning a proposition, not a slice
or `str` operation, and applied to one argument per parameter, elaborates
to `SurfaceTerm::NativeApply`, its arguments typed as an Integer
application's are, at the definition instantiated for its arguments.
Lowering
builds the application (`native_function_application`) as the Syntax
lowering does.
A native operand's `let`, one lowering does not reduce first, elaborates to
`SurfaceTerm::NativeLet`: an algebraic value bound as written, or a native
value, for a native body elaborated with the name at the type the `let`
declares, where it declares one. The value's own type is not read, since
where it is known depends on the scope elaboration runs in.
Lowering builds it with the helpers the Syntax lowering now shares
(`algebraic_let_to_spec`, `native_let_to_spec`). A `let` of an Integer
value, which lowering refuses there, stays `Untyped`.
A native operand's cast, `(T) e` of a native `e`, elaborates to
`SurfaceTerm::Cast` under the cast's integer rule (`cast_to_spec`, shared
with the Syntax lowering). Elaboration makes the decision lowering made
from typing: a byte-view cast lowering refuses stays `Untyped`.
A native operand that is a C expression the front end resolved, such as a
constant, a qualified C name or a multidimensional array element, other
than a name, elaborates to `SurfaceTerm::Program`, which lowering reads as
that expression. Elaboration makes the decision lowering made from typing:
one lowering refuses as an untyped pointer access stays `Untyped`. So does
an element read through a region or `result`.
A C name in a native operand is typed from declarations. A spelling with a
declared type elaborates to `SurfaceTerm::Name` at that type, and a binder
the clause declares, read by its C spelling, to a `Name` at its binder's
declared type. A name the front end resolved (a local, static or the
contract result) elaborates to `SurfaceTerm::Program` of that name. A
generated binder is typed only where the clause declares it: elsewhere only
the value lowering bound it to would type it, so it stays `Untyped`.
A native operand's field read, `s.f` or `p->f`, elaborates to
`SurfaceTerm::Field` holding the read the front end resolved, which
lowering lowers as it did. Elaboration makes the one decision lowering made
from typing: a base that is a C value with no fields stays `Untyped`, so
lowering refuses it as before. A read through a region's parameter or
result, at another state (`old`, `at`, `exact`), or through `result` stays
`Untyped` too.
An algebraic comparison's operands are algebraic Surface terms
(`algebraic_surface_term`). A constructor application whose type and
variant lowering resolves elaborates to `SurfaceTerm::AlgebraicConstructor`,
each field at the kind the type's definition gives it
(`SurfaceField`): an Integer field an Integer operand, an algebraic field an
algebraic term, and a C-valued field a `SurfaceProgramField` at its field
type: a literal `0` at a pointer type the typed null pointer, an integer
constant at an integer type that type's value, and any other native operand
with the conversion lowering applies (`FieldConversion`: coerced to an
untyped pointer field, widened from another integer type, or kept). A
constructor with a C-valued field lowering refuses stays `Untyped`. A call of a function returning an algebraic value, not one
lowering specializes, elaborates to `SurfaceTerm::AlgebraicApply` at the
definition instantiated for its arguments, its arguments typed as an
Integer application's are. A program value of an enum type, which lowering
reads as the algebraic value it holds before reading any other form,
elaborates to `SurfaceTerm::EnumValue`, the value a native operand; the
decision lowering made from typing is elaboration's. A `match` whose arms an
Integer `match` would type elaborates to `SurfaceTerm::AlgebraicMatch`, each
arm's body an algebraic term; lowering takes the result type from the first
arm, and a match of a rigid result over a constructor is the arm it selects,
as the Syntax lowering does. A name bound to an algebraic value whose type
is known here elaborates to `SurfaceTerm::AlgebraicName`, which lowering
reads among the algebraic bindings. A variable the parser resolved to an
algebraic binder, with its type, elaborates to
`SurfaceTerm::AlgebraicVariable`, which lowering reads among the algebraic
bindings or as the binder's symbolic variable, as the Syntax lowering does.
An algebraic `if c { a } else { b }`
elaborates to `SurfaceTerm::AlgebraicIf`, its condition a clause and its
branches algebraic terms, which lowering requires to have one type.
An algebraic body's `let`, one lowering does not reduce first, elaborates to
`SurfaceTerm::AlgebraicLet`: its value an Integer, algebraic or native
`SurfaceLetValue` as lowering classifies it, bound as a proposition's `let`
binds it (`let_body_environment`), for an algebraic body. An algebraic
`old(e)` and `at(p, e)` elaborate to `SurfaceTerm::Old` and `SurfaceTerm::At`,
their operand an algebraic term typed in that state's scope; lowering reads
it at the entry, or at the recorded state `p` names, refusing an unresolved
point as before. `to_nat(e)` elaborates to `SurfaceTerm::ToNat`, its
operand an Integer. An algebraic application lowering inlines, because it
passes a callback or returns a proposition, elaborates to
`SurfaceTerm::Specialized`, its body an algebraic term. A resource field the
parser typed as algebraic elaborates to `SurfaceTerm::AlgebraicResourceField`,
which lowering reads as before (`lower_algebraic_resource_field`). A
program's constructor of a `spec enum` elaborates as the constructor it
applies to its fields' program values, as lowering reads it.
Every other algebraic term stays `Untyped`.
A value claimed as a proposition elaborates as lowering reads it
(`elaborate_proposition_value`): a lambda application is its reduction, a
written `true` or `false` is `SurfaceProposition::Truth`, a call of a
`Prop` function is its specialized body, a written proposition
is that proposition elaborated as a clause, a `let` of a `Prop` value is its
body with the value substituted, a `let` of an Integer, native or algebraic
value is `SurfaceProposition::Let`, binding it for a body elaborated with
the name at its type (an algebraic value an algebraic term), `at(p, v)` is `SurfaceProposition::At` with `v` elaborated in that
point's scope, and a `bool` value `v` is the comparison `v == true`. The
debug check reads only a written `at(p, P)` as a binder form
(`with_binder_forms_as_written`): an `at` a value reads is elaborated by
`elaborate_proposition` too.

A Surface proposition keeps the Syntax of its `Untyped` and binder parts as
a `SyntaxRef`, a `Cow`: borrowed from a clause as written, so elaborating
written source copies nothing, and owned for a proposition elaboration
builds, such as a specialized body, which no written clause holds
(`SurfaceProposition::into_owned`).
A `defined(e)` proposition whose operand is native, neither an Integer, an
algebraic value nor a sequence, elaborates to `SurfaceProposition::Defined`
with `e` elaborated as a native comparison's operand is
(`native_operand`). Like a comparison, it is elaborated by
`elaborate_proposition`, so the lowering-context elaboration the debug
check compares against types it too. Lowering lowers that Surface in a
context that checks its operations' definedness, as it lowered the Syntax.
Lowering resolves the name and the state its memory is read in
(`lower_surface_array`) and reads the element there. A name read through
an aggregate's entry value, `result`, and a name with no declared element
type stay `Untyped`.
A proof clause of a C function written at a position the front end
records is elaborated with that position's declarations instead. The proof driver elaborates that clause itself
(`elaborate_proof_clause`) and hands lowering the Surface
(`ElaboratedProofClause`). Its scope is read from declarations alone
(`DeclaredScope`):
- The Click names the proof binds, from its integer and algebraic values.
- The C names in scope at that position, from the function's declarations
  and the locals the C front end records.

The positions, and the C names in scope at each:
- **An execution frontier:** the frontier's next statement. The C front end
  records a scope on each statement's site, where the statement starts. A
  `for` loop's test, step and body take its head's. Past the last
  statement, the scope is the end of the body.
- **A returned outcome, focused or as a fixed-state outcome case:** the
  parameters alone, recorded before the body opens. Once the function has
  returned, its locals have left scope.
- **A loop phase, its initialization or its exit:** the loop head's.

A fixed-state proof carries its position as a `ClauseScope`.

At a position, a C declaration has the type its value has in an expression:
- An array is a pointer to its first element.
- A struct-valued parameter or result is the pointer to its storage.
- A struct-valued local has none.

A binder the clause declares hides a C name of the same spelling. Lowering
lowers the driver's Surface (`lower_elaborated_proof_clause`) and does not
elaborate the clause again.

The Rust and C++ front ends bind a local by its spelling alone, except
Rust's repeated names, which get one binding each. For each such local the
front end records the declared type (`ImportedFunction::spelled_local_types`):
- Rust records a slice's wide pointer type or a scalar's type.
- C++ records the type a parameter of the local's type would have. It
  records nothing for a reference or a struct value, and nothing for a
  spelling that two scopes declare at different types.

`Declarations` reads that type for a name no binding resolves. That is
enough for these front ends' clauses at each of the positions above.

A contract refinement's clauses are written in the contract's scope: its
parameters and result, with no locals. The refinement proof's
`ClauseScope` is the contract's signature as an `ImportedFunction`, whose
spelled-locals table is empty: a function made from its signature alone,
as a contract, a theorem or a user tactic's is, binds no locals.

Every proof clause of a function is elaborated by the proof driver. Only a
fixed-state proof built with no position, as unit tests build one, has its
clauses elaborated in lowering.

A loop's invariants are elaborated once, before the function is lowered
(`elaborate_loop_invariants`). They are elaborated at the loop's head, from
the function's declarations and the C names the parser records there, with
the loop's `iterations` bound, and `loop_invariant_checks` lowers that
Surface. A Rust loop invariant's locals are typed from the Rust front end's
spelled locals, where lowering's own elaboration left them untyped.

A `branch ensuring` fact is elaborated where it is written: at the branch,
in the scope where the branch statement starts, since the arms' locals have
left scope at the join. It binds no Click names of the proof, and
`lower_branch_interface_fact` lowers that Surface. Lowering's own context
bound no C locals there, so its elaboration left them untyped.

A contract summary's clause lowered with its predicates still folded goes
through the contract's stored elaboration, as the unfolded clause does.

`Declarations` reads names' C types from kernel states (the entry state, the
entry values, and the state that declares the clause's locals) for names that
no C scope resolved, which is most names in function contracts and fixed-state
proofs. That is lowering reading kernel state to decide types, because
elaboration runs inside lowering. `GlobalDeclarations`
(`languages/interface.rs`) holds a function's global and static objects'
declared types, and debug builds check the two global lookups against it where
the lowering context has the function. Threading these declarations down
through every lowering path into proof and resource code was tried and
abandoned: it moved the input to the decision
([Data flows one way](#data-flows-one-way)). Instead, clauses are elaborated
before lowering, starting with function contracts, whose scope is fixed: the
function's parameters, result and globals.

Still to do in stage 2: elaboration runs where lowering reaches a comparison,
not as a pass before lowering; the raiser still returns Syntax and keeps its
guessing special cases; and arithmetic kind is still chosen by which lowering
function the comparison's kind calls.

## Open questions

- **Point-dependent types: answered.** Lowering's lookup (`c_variable_type`)
  reads only declared types: the function's result type, a resolved
  binding's type, parameters' declared types and entry values, locals at
  entry, and a state's local object types. A C local's type never changes as
  the program runs. What depends on the point is only which locals are in
  scope there, through blocks and shadowing. So elaboration needs a typing
  environment for the proof's position: the declared parameters and the
  locals in scope at it. In an execution proof that position is the step's
  frontier, so a proof statement is elaborated when its step is reached,
  still once and before lowering.
- **Abbreviation.** The printer needs one rule for when a cast or `to_integer`
  may be left out: exactly when elaborating the shorter text gives the same
  Surface term.
