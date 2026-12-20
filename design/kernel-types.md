# A canonical type language for Kernel Click

Status — all seven stages implemented. The [type module](../src/kernel/types.rs)
owns type identity and formation. The [term module](../src/kernel/primitives/kernel_term.rs)
owns expression construction. The [migration record](#migration-record)
lists the representations retired and the compatibility boundaries retained.

## Design check

- **Part** — Frontends, Symbolic execution and Proof construction (fast).
- **Why here** — forming a term requires its immediate operands' types.
  No proof search can choose the type of a written operand.
- **Fast** — scalar types are inline. A variable-sized application or
  declaration probes a weak pool by a fingerprint of the constructor,
  payload and immediate child identities. Collisions compare exact keys.
  A schema lookup selects a nominal key in its declaration graph.
  [Shared-type scaling](../src/scaling_tests/kernel/types/application.rs)
  checks depth and unrelated live types at 16, 64 and 256. Array length
  is data, never a loop bound.
- **Slow** — no search, budget or expansion changes.
- **Fact-stable** — formation reads no path facts. Neither proving an
  equality nor learning a layout changes an existing term's type.
- **Failure** — a partial projection returns `None` outside its domain.
  A declaration or expression builder rejects malformed input before
  reduction. For a scoped operand the evaluator can check its actual
  type only after resolving the binding. Surface supplies source locations.

## One type, several uses

Give each expression a canonical type. Establish it while constructing the
expression, using its operator, immediate children and any selected declaration.
Keep the type available in constant time. A caller that needs a more specific
domain obtains a checked view of the same type.

For example, consider a table of seven pointers to signed 32-bit integers.

```text
Array(Pointer(I32), 7)   →   Pointer(I32)   →   I32
                       element           pointee
```

The array's length belongs to its type. A slice's runtime count belongs to
its value. A reference to array contents in a specification carries a
pointer and a selected program point. A mathematical sequence has neither
storage nor an address. All four can share an element type without sharing
an identity or a set of operations.

## Vocabulary and formation

Use a first-order language with the following constructors. A well-formed
type can still be outside the supported domain of a particular operation.

| Form | Formation and meaning |
| --- | --- |
| `Bool`, `Integer` | Logical Boolean and mathematical integer. Propositions remain a separate syntax. |
| `Machine(format)`, `Float(format)` | Current signed and unsigned 8, 16, 32, 64 and 128-bit integer formats, or IEEE binary32 and binary64 respectively. |
| `Void` | C void and the existing no-result marker. Its presence grants no storage or binder operations. |
| `Struct(id)`, `Union(id)` | Nominal objects. The declaration supplies the layout, which may still be incomplete when a pointer to the object is formed. |
| `Pointer(T)` | A pointer to its declared target. C `void *` is `Pointer(Void)` and retains C conversion rules. Click's untyped address is `Pointer(Opaque)`. |
| `Array(T, n)` | Fixed storage with a 32-bit unsigned bound. Each dimension and element type contributes to identity. |
| `Slice(T)`, `Str` | Unsized targets. `Pointer(Slice(T))` and `Pointer(Str)` are wide values. A string retains its UTF-8 invariant even when the data pointer is a byte pointer. |
| `Function(signature)` | A function designator. Its pointer retains the callback signature, including applicable pointee qualifiers and exceptional outcome. |
| `Seq(T)`, `ArrayRef(T)` | Mathematical sequence and specification array argument, each over its permitted elements. Preserve the current empty sequence with no selected element type until context supplies one. |
| `Param(binder)` | Rigid type introduced by a declaration. Scope determines identity. |
| `App(decl, args)` | Application of a checked datatype declaration at its declared arity, with admissible arguments. Tuples use the existing tuple declarations. |

`KernelType::Bool` is the type of a logical truth value. `Program(Bool)`
retains the storage role of a C Boolean. The latter admits a truth value
as an operand through `KernelType::accepts_operand`. This bridge never
equates the types or suppresses Boolean normalization at a byte boundary.
The raw `Bitvector32` binder has no implicit signed interpretation.

### Identity and declarations

Type equality compares constructors, exact parameters and child identities.
It never unfolds a recursive declaration, evaluates a value expression or asks
the prover. Compatibility, conversion and equality have separate APIs.
In particular, compatibility with a void pointer cannot equate two distinct
pointee types.

Keep declarations in a checked environment. For `List(T)`, the declaration
provides `Nil` and `Cons(T, List(T))`. Instantiating `List(I32)` substitutes
`I32` for the bound parameter in the selected constructor fields. The tail
refers back to the same application. Do not expand the tail. Retain the
current checks for grounded recursive types, constructor schemas, object
classes and exhaustive matches. A caller cannot choose a schema by spelling
a name. An imported identity must resolve to the same checked definition,
including its scope and schema, or be rejected.

Current `TypeParameterName` handles can denote a rigid parameter, keyed
symbolic layout, opaque library instance or complete datatype. Preserve this
distinction when resolving a handle. Abstract size does not follow from
having a name. Keep `sizeof(T)` and `alignof(T)` as value expressions.
See [abstract types](abstract-types.md) and [tuples](tuples.md).

### Representation and lifetime

`KernelType` is the result stored on a term. Small, closed types carry
their canonical representation inline. They need no global table.
`TypeApplication` is a shared nominal key. Resolving it in
`AlgebraicSchemas` selects a constructor definition. `AlgebraicType` holds
that interned identity and the schema graph needed to interpret its fields.
Equality and hashing use the identity. Sharing a term that retains particular
field evidence also requires agreement on its graph. The equality graph
uses this type directly as part of a constructor, variable, call or read key.

The pools share immutable keys across sessions and keep only weak references.
Dropping the last handle releases its children. Each insertion performs
bounded bucket maintenance. A fingerprint selects candidates only. Order
is structural, and no address or creation number is printed or hashed.
Named program carriers remain process-lived for the existing four-byte
`Copy` slots. Their names, keyed layouts and declaration contents supply
their stable spellings, ordering and hashes. The slot itself is private.

`MachineIntegerType` is the single format descriptor. A width and a
signedness select one of ten formats. Its range, mask and byte width are
properties of that descriptor. `Sort::INT32` and `Sort::INT64` are
constants of `Sort::ProgramInteger`. Previously the same signed binder
could open to the same body yet miss the fact key of a binder built through
the other constructor. Both alpha equivalence and indexing now see one
identity. Raw words and arithmetic values still have separate domains.

### Compound types

[ProgramType](../src/kernel/types/program.rs) is the closed program subset.
A numeric leaf carries a machine integer or floating format. A record leaf
identifies a struct or union by its declared tag, even before a definition
is available. Layouts stay with the declarations in each program.

The kernel and [InterfaceType](../src/languages/interface.rs) share
[constructors](../src/types.rs). Each parent has an interned child and
fits within 16 bytes. For example, `node.ptr().array(4)` declares four
pointers and `node.array(4).ptr()` points to all four nodes. Both have
`node` as their base type. The target of a wide pointer is an unsized
`Slice(element)` or `Str`. A second pointer around that value is thin.
Frontends check the declarators each source language admits independently
of the constructors.

A source component retains its character spelling and integer rank.
Its interned node stores the corresponding kernel component. Projecting a
declaration into the kernel follows a single edge, including for a pointer
to a nested array. Each array bound contributes to identity, even when
the complete object would exceed the storage model.

[CallbackSignature](../src/kernel/types/callback.rs) interns a result,
the ordered parameter types, each pointee qualification and the exceptional
outcome. A function pointer has a `Function(signature)` target. The current
callback boundary admits up to thirteen parameters. Declarations without
a prototype can carry the unspecified signature.

### Declarations and substitution

The frontend lends a [field view](../src/surface/datatype_declarations.rs)
to [DatatypeDeclarations](../src/kernel/types/declaration.rs). The kernel
resolves constructor names and type parameters once. Each declaration has
its own numbered parameter slots. Substituting a parameter reads that
slot from the current arguments. A field declared with a pointer, array
or slice around a parameter substitutes the leaf and rebuilds its enclosing
constructors. For example, taking `T` to be `struct node *` turns `T **`
into `struct node ***`. No name from a nested declaration can
capture a caller's argument. Free rigid names retain their meaning in the
enclosing proof. Declaration formation rejects unknown names, incorrect
arity, invalid pointer classes and recursion that changes its arguments.
A work queue starts from finite constructors and marks declarations as
their required fields become inhabited.

Instantiation evaluates a table of distinct field operations in dependency
order once for each selected application. Fixed nodes are shared. A worklist
visits referenced applications, including the other members of a recursive
group. For example, instantiating `List(I32)` adds a nominal reference to
`List(I32)` in the tail. That edge never copies or unfolds the definition.

Interning a finished definition requires its fields. To avoid rebuilding them
on every use, the kernel remembers the result of selecting an application
in one compiled declaration environment. The lookup key pairs that scope
with the exact `TypeApplication`. The same spelling and arguments in another
environment can select a different definition. The scope number serves
only this lookup. It never contributes to a type, a proof or its ordering.

An outer verification starts with an empty table. Each function pays for
its first use of a selected instance through the existing
[`MemoCharge`](../src/instrumentation.rs) accounting. Later uses in that
function pay for lookup. An uncharged diagnostic may read a completed
instance and cannot populate the table or consume a first use.
[Scaling tests](../src/scaling_tests/kernel/types/declaration.rs) vary the
number of fields and unrelated declarations and check these costs across
functions.

The [schema graph](../src/kernel/types/datatype.rs) interns each strongly
connected component with its direct imports. A child's identity survives
selection through two different parents. A different reachable definition
changes the parent identity even if the child's spelling stays the same.
Field object classes required by a declaration are part of its type.
Additional evidence used for a fresh field stays on the selected schema.
Program carriers retain both.

An opaque library instance keeps its application with typed arguments,
including when carried in a program slot. It has no constructors and a
fixed model width. A rigid parameter with the same printed name keeps
its abstract layout. A displayed name cannot register a library type or
change the meaning of an earlier declaration.

### Roles and evidence

- Keep source names, ranks, qualifiers and record declarations in the
  frontend where possible. Retain anything needed to raise a fact back to
  the same Surface term. Surface field instantiation supplies source
  types for inference and diagnostics. The kernel uses declaration slots
  to determine field identity. Preserve callback qualifiers in signature
  identity.
- A program type, binder domain and resource field each admit a subset of
  types. Use private checked constructors. A domain requiring an original
  C object class carries that requirement explicitly. A cast cannot supply
  the evidence. Keep provenance, ownership, bounds and borrow permissions
  on values, resources and proofs.
- A constructor observation maps its fields to equality keys in declaration
  order. Two pointer fields can share a storage key while their producers
  carry different access evidence. The key preserves the field type. Only
  the written producer supplies evidence when replacing a field or opening
  the constructor.
- Keep the callee's declared result, the written producer and the current
  observation distinct. Observing a signed 32-bit call at unsigned 32 bits
  preserves the call's declaration. A numeric conversion can change the
  value. Neither is type equality. See [machine integers](machine-integers.md).
- Keep load decoding separate. For example, reading a slice count returns a
  64-bit value but selects metadata from the whole wide cell. An ordinary
  integer load has a different identity. Proof arguments such as execution
  states, offsets and recorded read points retain their own syntax.
- Keep logical functions in the declaration language and resources in
  their existing logic. Neither needs a program callback representation.

### Binder inventory

The binder determines the type of a use through `Sort::value_type`. For
the reverse direction the caller must select the role.

| Role | Binder | Expression result |
| --- | --- | --- |
| Condition or Boolean contract let | `Condition` | `Bool` |
| Stored Boolean field in case analysis | unsigned 8-bit machine integer | `Program(UInt8)`, subject to Boolean normalization |
| Mathematical variable | `Integer` | `Integer` |
| Machine variable | signedness and width of the declaration | the same machine format |
| Raw word | `Bitvector32` | no implicit numeric view |
| Address or wide pointer | pointer type, plus original object class where required | declared pointer type, with evidence kept on the value |
| Logical datatype or rigid variable | resolved algebraic type | same resolved type |

Contract lets use `Sort::for_program_value`. Floating-point values, ordinary
fixed arrays and void have no such binder. A checked
[PointerDomain](../src/kernel/types/domains.rs) admits a thin pointer or a
slice. Only object pointers admit a required C object class. Creating a
symbolic value, substituting a witness and choosing the address space for
alpha renaming all consult that domain. A pointer array can bind an address.
A C function cannot return an array by value.

[Branch joins](../src/kernel/api.rs) and [loop exits](../src/kernel/loops.rs)
use the declared type to create each fresh local. A changed 128-bit integer
receives a variable of exactly that format. A changed algebraic local keeps
its declaration. Loop exits model a stored Boolean as a fresh byte and a
64-bit C word as a fresh integer with a complete word identity. Neither a
word identity nor an integer variable authorizes pointer access.

`ProgramType::is_model_value` is the program subset shared by sequences,
logical datatype fields, model type arguments and resource models. It
excludes callbacks, void and ordinary array objects. A pointer array still
supplies its address.
Surface uses the same rule when accepting a written field. In the kernel,
a monomorphic algebraic declaration checks each field as it selects its
imports. A generic declaration checks fixed fields once, then checks
incoming arguments, including nested applications, before substitution.
A nominal key can still describe storage. For example, two opaque buffer
instances can carry arrays of different lengths in their keys. Neither
key admits an array as a stored model field.

A program struct has a different role. Surface projects its field list
with `DatatypeDeclaration::record`, selected by the program's struct
metadata. The kernel gives it one constructor in field order. A record
can hold another record, a callback slot or a fixed inline array. Its
fields cannot be void or mathematical integers. The slot preserves the
callback signature and the array preserves its cell type and length.
Describing those fields grants no access to their storage. A written
model declaration cannot opt into the record rules by its name.

A [resource schema](../src/kernel/types/fields.rs) accepts mathematical
integers, resolved algebraic types and model program values. The role
excludes logical conditions, array references and sequences. The field
projects to its expression type through `ResourceFieldType::value_type`.
Its symbolic value comes from the checked schema. The caller supplies
fresh identities in declaration order and records their scope and origin.
Admission still validates an external algebraic value against its full
schema. A retained root can supply its type without a native export.

### Construction

Surface resolves names, instantiates generic arguments and inserts conversions.
Each builder consumes its immediate inputs once. The table gives the checks
that matter when adding a producer or a rewrite.

| Operation | Formation | Reconstruction |
| --- | --- | --- |
| [Variable](../src/kernel/primitives/kernel_term.rs) | Admit an expression result. Refuse a storage-only type or a call argument such as an array reference. | Preserve the type when renaming the variable. |
| [Array reference](../src/kernel/primitives/kernel_term/pointers.rs) | Select a supported cell type and an object pointer. A non-null address must have a compatible target. | Read the element from `KernelType::ArrayRef`. Preserve the chosen point for a non-null reference and omit it for null. |
| [Conditional](../src/kernel/primitives/kernel_term/conditional.rs) | Check the logical guard and both arm types before selecting either arm. | `written_conditional` preserves both written operands. The reducing constructor can select an arm or simplify equal arms. |
| Logical equality | A Boolean equation requires two logical conditions even when the operands are identical. An algebraic equation requires one resolved datatype. | The written operation keeps both sides. The Boolean constructor can reduce a reflexive equation to true. |
| [Pure application](../src/kernel/types/function.rs) | Select the monomorphized signature. Check arity before lowering operands. Check explicit argument types at binding and scoped values at evaluation. | [Call rewrites](../src/kernel/primitives/kernel_term/call.rs) preserve slot types, the declared result and the current observation. A synthetic arithmetic key never acquires a declaration. |
| [Constructor](../src/kernel/primitives/kernel_term/matches.rs) | Select a variant and its arity. Check each arriving field against the selected declaration, including nested types and original pointer classes. Finish only after the last field. | Retain the declaration. A same-typed pointer replacement must still carry the required evidence. |
| [Match](../src/kernel/primitives/kernel_term/matches.rs) | Select every variant exactly once. Bind its fields in the arm's own scope. Derive the result from the first body and check the others against it. | Preserve the variant, number and types of binders, scrutinee domain and result. Renaming stays local to each arm. |
| [Fold](../src/kernel/primitives/kernel_term/folds.rs) | Check both bounds against the index domain and the body against the initializer. Reject coincident binders in one domain. | Reuse the checked constructor after scoped substitution. A rewrite preserves the accumulator type. |
| [Sequence](../src/kernel/primitives/sequence_values.rs) | Select an element type as each literal element enters storage. Check concatenands before dropping an empty side. | A substitution visits each shared node once in its environment and preserves the element type. |

The empty literal has `SequenceType::EMPTY`. Its use alongside a typed
sequence selects a common element type without mutating the literal.
A typed empty sequence retains its choice. Concatenating an empty
`Seq(UInt8)` with `Seq(Int32)` fails even though dropping the empty
operand would leave a valid expression. Sequence nodes remain a shared
tree. `Term::value_type` exposes their type as `KernelType::Sequence`.
Execution states and raw words stay in their proof-specific syntax.

Surface prepares each concrete pure function's signature while indexing
its declaration. The three kinds of value call share that declaration
through elaboration and lowering. The source retains the declared pointer
classes and the kernel signature supplies the parameter and result types.
A formation error is reported at the call that selects it. A generic call
first infers its type arguments, then projects the selected instance.
Higher-order and proposition-valued functions specialize their bodies.
A theorem's abstract callbacks live only in its local environment.

A written constructor follows the same rule. Elaboration selects its
resolved datatype and reads the variant's fields directly from that
declaration. Lowering retains this selection. Changing the length of a
datatype or function name has no effect on the work of binding the
prepared operands.

A callee that returns a pointer needs bounds, provenance and access
metadata. The evaluator obtains these from its existing pointer producer
after checking the arguments. A signature alone cannot establish a memory
fact. Likewise, constructing a typed arithmetic expression never discharges
overflow, definedness or ownership obligations.

### Compatibility and proof artifacts

Native inputs still carry their written representation at the import
boundary. An exact import can preserve syntax that a reducing constructor
would simplify. For example, a proof may need the original match in order
to record a rewrite. Tests also construct malformed inputs to check refusal.
The raw representation of a native input confers no proof authority.

The [C proof artifact identity](../src/surface/verification.rs) covers the
immutable input bundle, canonical Click source, target and
[resource semantics version](../src/kernel/mod.rs). Internal discriminants,
intern slots, pool addresses and fact-tree shape never enter that digest.
This migration changes internal keys and can change parenthesization in
a printed diagnostic. It preserves the resource and stable-view rules,
including the original-class requirement on pointer fields. The old
fallback for wide integers at a join stopped at a pointer-type assertion
before it could produce a proof. Removing it does not invalidate existing
certificates. The migration keeps version 75. A change in what a certificate
authorizes would require a new version.

## Migration record

The stages below also give a checklist for extending the language. Migrate
a producer and its consumers together. Keep an old form only at a boundary
that still has a distinct meaning.

1. **Vocabulary and formation.** The initial `ProgramShape` projection
   inventoried the supported forms. Its cases now live directly on
   `ProgramType`. Tests preserve void pointer refusals, pointer array
   access and the separate plain `char` spellings.
2. **Compact identities.** Inline closed types and intern variable-sized
   keys by exact contents. [Identity tests](../src/kernel/types/intern.rs)
   exercise collisions and reclamation. [Scaling tests](../src/scaling_tests/kernel/types/application.rs)
   vary the depth of a shared type and the number of unrelated live types.
3. **Machine types and binders.** One machine format supplies the range,
   byte width, program type and binder. The two signed index spellings
   now identify the same sort, including in substitution and fact keys.
4. **Compound program types.** Pointer, array, slice and callback payloads
   replaced enumerations of whole types. [Round trips](../src/interface_types.rs)
   and the callback tests cover both directions and refusal limits.
   [Scaling tests](../src/scaling_tests/types.rs) vary the depth of declarators
   and check projection and hashing costs.
5. **Declarations and substitution.** Lexical parameter slots and checked
   application keys replaced textual substitution and registration by
   printed name. Test recursive groups, shadowing, tuple arguments,
   opaque applications, unrelated declarations and forged nested schemas.
6. **Typed expressions.** Constructors and rewrites use the formation rules
   above. [Call scaling](../src/scaling_tests/kernel/types/function.rs)
   distinguishes a wide argument list from deep shared operands.
   [Surface binding](../src/scaling_tests/surface/lowering/annotations/tests.rs)
   checks that binding a prepared call visits each operand without
   rebuilding the signature.
7. **Retirement.** Removed the temporary shape projection, duplicate signed
   sorts, parallel pointer sorts, independent argument type switch,
   repeated array element descriptor, Surface's per-lowerer datatype cache
   and duplicate tables for numeric names, model fields and fresh locals.
   The remaining projections describe source spelling, storage, binder
   evidence, logical values or proof syntax.

For changes to storage or the proof boundary, run the focused formation
and scaling tests, the lowering stability audit and the full development
gate on 8 GB with swap disabled. Record test selection, peak memory and
cold build time. Expanding the supported language or admitting arbitrary
value expressions into type equality requires a separate design decision.
