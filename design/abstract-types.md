# Abstract types: generic code verified once for every `T`

Status: approved (2026-12-01). Step 1's `alignof(T)` term and `aligned(p,
alignof(T))`, step 2's zero-byte ranges and size-zero split at concrete
instances, and the first half of step 3 (the split at an abstract `T` and
`sizeof(T) <= isize::MAX`) are implemented; the rest of step 3 and steps 4-5
are not.

## Scope

Rust code generic over a type, `Box<T>`, `Vec<T>`, `Option<T>`,
`Stack<T>`, any `RandomThing<T>`, is verified **once**, at its abstract type
parameters, and every instantiation uses that proof. This design says what a
proof may know about a value of an abstract type `T`: its layout, what it
owns, and how it is dropped. It is the model `Box<T>` needs first and every
other generic container needs after it.

Monomorphizing, verifying each instance at its concrete types, is not this
design. It cannot verify a library once for its users, and an instance's
proof would differ from its siblings' only where the generic code depends on
facts the abstract proof cannot see.

## Problem

`fn boxed<T>(x: T) -> Box<T> { Box::new(x) }` imports, and its contract
calls the library's `Box::new<T>` at the abstract `T`. Two clauses of that
contract have no meaning there:

1. `ensures aligned(result, alignof(T));` — `aligned(p, n)` takes a number,
   and an abstract type's alignment is none. The instantiation is refused at
   parse ("the alignment of an abstract type is not one number").
2. `allocates(result, sizeof(T));` — an allocation needs `1 <= bytes <=
   PTRDIFF_MAX`, and nothing gives that for `sizeof(T)`. It is not only a
   missing fact: a zero-sized `T` has size 0, and Rust's `Box::new` of one
   allocates nothing.

A third problem waits behind them. A generic resource's type parameters are
bound by `Copy` or `Clone` (`docs/reference/rust.md`, generic resources), so
a value of an abstract type owns nothing. `Box<T>` at `T = Box<u32>` owns the
inner box too, and dropping the outer box drops it. A generic proof that
cannot say "whatever `T` owns" verifies only containers of values that own
nothing.

## Today

- `sizeof(T)` is a term, `sizeof<T>`, that is each instance's own number
  (`TypeParameterName::size_term`). A raw pointer to a `T` designates
  `p[0u64..sizeof(T)]`.
- A generic struct's instance at an abstract `T` has a symbolic layout:
  fields at `offsetof` terms and a size `sizeof(Wrap<T>)` term; two fields of
  one object are apart whatever their offsets.
- Type resources (`type Box<T> { owns allocation(self, sizeof(T)); owns
  *self; }`) and derived type resources for crate structs and enums exist for
  concrete types.
- Drop glue generic over its parameters is verified once
  (`impl<T> Destruct for generic_stack::Node<T>`), for `T: Copy`.

## The model

### 1. Layout terms and the facts every type has

Each abstract type `T` has two layout terms, `sizeof(T)` and `alignof(T)`,
and the facts Rust guarantees for every type:

| Fact | Rust's guarantee |
|---|---|
| `alignof(T)` is a power of two, `alignof(T) >= 1` | alignment of every type |
| `sizeof(T) % alignof(T) == 0` | size is a multiple of alignment |
| `sizeof(T) <= isize::MAX` | every type's size fits `isize` |

`sizeof(T)` may be 0. As what every layout satisfies is decided today
(`docs/internals/kernel.md#symbolic-layouts`), these facts are decided by
recognizing the terms, never stated per proof, and they hold at every
instantiation because every concrete type satisfies them. Each arrives with
its first consumer: `sizeof(T) <= isize::MAX` with step 3's allocation at an
abstract `T`. At a concrete instance the size is a number and needs no
fact.

`aligned(p, a)` takes an alignment term. With a number it is today's fact,
`(address(p) & (n - 1)) == 0`; with `alignof(T)` it is the same comparison
at the term, `(address(p) & (alignof(T) - 1)) == 0`, so `aligned(p,
alignof(T))` follows from itself, and a generic claim that `alignof(T)` is
any one number is refused. At an instance, the clause is read at the
type argument, where `alignof(u32)` is 4. A generic struct's size, alignment
and offsets are terms over its parameters' terms, as its size and offsets
are today, with its alignment the maximum of its fields'.

### 2. Size zero

Rust never calls the allocator with size 0: `Box`, `Vec`, `RawVec` and
`Rc` each test `size_of::<T>() == 0` and use a dangling, aligned, non-null
pointer instead. The library states that:

```click
type Box<T> {
    if sizeof(T) != 0 { owns allocation(self, sizeof(T)); }
    owns *self;
}

fn Box::new<T>(x: T) -> Box<T> {
    if sizeof(T) != 0 { allocates(result, sizeof(T)); }
    produces *result;
    ensures result != 0;
    ensures aligned(result, alignof(T));
    ensures *result == x;
}
```

`*self` of a zero-sized `T` covers zero bytes. Owning it owns nothing,
loading it reads the type's one value, and storing it writes nothing. This
is the ownership model taking a zero-byte range, not a special case of
boxes. At a concrete instance the condition is a number, so it folds away
where the contract is read, and existing boxes of structs and scalars see
their contracts unchanged. At an abstract `T` it is an ordinary contract
condition (step 3).

### 3. What an abstract type owns, and its drop

Each type parameter `T` has an abstract type resource, `T(v)`: what a value
`v` of type `T` owns. It is opaque in generic code, as a trait object's state
is, and is passed, held and given up like any resource. At an instantiation
it is the concrete type's own type resource. `Box<u32>(v)` for `T =
Box<u32>`, and nothing for `u32`.

Holding a value of `T` holds its `T(v)`:

```click
type Box<T> {
    if sizeof(T) != 0 { owns allocation(self, sizeof(T)); }
    owns *self;
    owns T(*self);
}
```

Dropping a value of `T` is an abstract drop: a call that consumes `T(v)`.
At an instantiation it is the type's drop glue, which consumes the same
resource. Drop glue generic over `T`, a container's, calls it for each value
it holds, and the bound `T: Copy` is no longer what makes a generic
container verifiable.

### 4. Any `RandomThing<T>`

With 1-3 a generic struct or enum needs no model of its own:

- its layout is terms over its parameters' (1);
- its type resource is derived from its fields' type resources, as a
  concrete struct's is, where a field of type `T` contributes `T(field)` (3);
- its drop glue drops each field, `T`'s abstractly.

A library type whose invariant its own unsafe code keeps, `Vec<T>`'s spare
capacity or `Rc<T>`'s counts, states a `type` declaration as `Box<T>` does.
Everything else is derived.

## Soundness

A generic proof uses only facts true at every instantiation:

- the layout facts of section 1 hold for every Rust type;
- a contract's `if sizeof(T) != 0` case split covers both sizes, so a proof
  that relies on an allocation has first shown the size is not zero;
- `T(v)` is opaque: generic code cannot unfold it, so it cannot rely on what
  a particular `T` owns.

An instantiation substitutes the concrete terms into a proof already
checked for every value they can take. Nothing is checked again per
instance.

## Acceptance cases

1. `fn boxed<T>(x: T) -> Box<T>` and `fn unboxed<T>(b: Box<T>) -> T` verify
   once, and `unboxed(boxed(x))` at `u32` returns `x`.
2. The same at a zero-sized type, `()` or a crate unit struct: no allocation
   is made or freed, and the box is not null.
3. `Box<Box<u32>>` through the generic functions: dropping the outer box
   frees the inner one, through `T(v)` at `T = Box<u32>`.
4. `struct Wrap<T> { value: T, count: u32 }` gets a derived type resource and
   drop glue; `Wrap<Box<u32>>` drops its box.
5. A claim true only for some `T` is refused in generic code: `sizeof(T) >
   0`, `alignof(T) == 4`, or a read of what `T(v)` owns.

## Plan

Each step is one pull request.

1. `alignof(T)` as a layout term, and `aligned(p, a)` at a term `a`
   (implemented).
2. Zero-byte ranges: `*p` of a zero-sized type owns nothing, and loads and
   stores through it touch nothing. Then the size-zero split in `type Box<T>`,
   `Box::new<T>` and `Box::drop<T>`, decided at each concrete instance
   (implemented; `design/charon-trial/zero-sized-boxes`).
3. `Box<T>` at a type parameter in the Rust importer and sidecars, with the
   size-zero split as a contract condition at an abstract `T` and the fact
   `sizeof(T) <= isize::MAX` (acceptance cases 1 and 2).
   - 3a (implemented; `design/charon-trial/generic-boxes`): guarded
     `allocates` and `consumes`. A call decides the guard from its facts or
     splits on it; the result is a fresh block only where the guard holds;
     `sizeof(T)` is recognized as at most `isize::MAX`; `*result` of a
     returned `Box<T>` is the whole `T`. `fn boxed<T>(x: T) -> Box<T>`
     verifies once.
   - 3b: the type resource `Box<T>(b)` at a type parameter, so generic code
     that drops a box (`fn unboxed<T>(b: Box<T>) -> T`) holds its guarded
     allocation; `Box<T>` at an instantiated parameter in the importer.
4. Abstract type resources `T(v)` and the abstract drop; lift the `Copy` and
   `Clone` bound on generic resources and drop glue (case 3).
5. Derived type resources and drop glue for generic structs and enums (case
   4), then a first library container with its own `type` declaration.

Acceptance case 5 is part of every step.

## Design check

```text
- Part: fast — layout facts and the `aligned` fact at a term (kernel);
  frontend — the library contracts, the importer and sidecar spellings;
  slow — none planned
- Why this part: an abstract type's layout facts are constructed where its
  layout is first named, and an instance substitutes terms into a checked
  proof; nothing is searched
- Fast: per abstract type a proof names, a constant number of layout facts;
  `aligned(p, alignof(T))` is checked by the term's identity, one lookup;
  a zero-byte range is an empty range, no walk
- Slow: none; a case split on `sizeof(T) != 0` is an ordinary contract
  condition the existing splitting writes out
- Fact-stable: `sizeof(T)` and `alignof(T)` are terms fixed by the type,
  never chosen by facts
- Failure: acceptance case 5
```

## Open questions

- **Uninhabited types.** `!` and empty enums have size 0 and no values.
  Generic code cannot tell them from `()`, and the model treats a value of
  one as unreachable where one is produced. Nothing here depends on it.
- **`?Sized` types.** `Box<[T]>` and `Box<dyn Trait>` are not abstract
  `Sized` types and are out of scope. They need wide pointers, as Rust slices
  have today.
