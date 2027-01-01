# Mutex operations as resource contracts

A caller should be able to replace a call to a verified locking helper with
a direct library call and use the same proof steps. The contract determines
which resources move. The runtime establishes when the transfer is safe.

The [selected interface](../reference/library/index.md#pthread-contracts)
declares the four mutex operations and both thread operations. A mutex
contract can name its storage and transfer protected state across the full
lifetime. Synchronous helpers can forward an abstract payload. A
[thread contract](#threads-as-deferred-calls) can name the pending worker
call and select it again at join.
See [the implementation boundary](#current-boundary-and-implementation-sequence)
and [the concurrency model](concurrency-contracts-and-diagnostics.md#remaining-gaps).

This refines [Concurrency contracts and failure explanations](concurrency-contracts-and-diagnostics.md).

## Ordinary library contracts

### Verifier design check

This changes the fast part of [verification](verifier-design.md). Every
explicit call must check its transfers, including calls replayed by expansion.
There is no new tactic or search. Resolve a declaration once by callee identity.
At a call, index the supplied map by formal binder ID and the ownership context
by the selected actual ID. Read the associated type from that authority.
Look up protocol state by initialization ID, a hold by acquisition ID and a
completion by creation ID. Maintain outstanding borrow counts on the affected
owner so destruction need not enumerate borrowers. Check equality of supplied
arguments through the existing equality index.

Charge for the instantiated clauses, selected footprints and actual state
delta. Never walk all instances of a resource family, all aliases of a mutex,
or all children of a parent to fill in an argument. Measure deterministic work
for lock, rejected unlock and join at 1, 16 and 256 unrelated live objects,
then vary sibling shares of the same mutex and outstanding invocations of the
same worker. Hold the selected transfer fixed. Include missing and stale IDs
and replay the expanded proof with search disabled.

### One declaration for callers and execution

The runtime loads `library/c/pthread.interface.click` against its declaration-only
header. Like the standard library, this interface expands its resource clauses
from its own declarations. Loading it needs no client imports. A client still
resolves its selected library and checks its own resource families and fields.

The C name table resolves the call. The interface supplies parameter types,
status guarantees and named transfers. The selected ABI supplies storage size
and alignment. The dependency identity includes the interface and the
synchronization specification.

A resource type can come from an earlier named input. `type_of(before)`
copies its resource family and captured arguments. A permission has an
associated type `payload`. The projection `type_of(access.payload)` denotes
that assertion. Neither projection reads protected memory.

```text
int pthread_mutex_lock(pthread_mutex_t *mu) {
    owns access: mutex_use(mu);
    produces guard: mutex_guard(mu);
    produces state: type_of(access.payload);
    ensures result == 0;
}

int pthread_mutex_unlock(pthread_mutex_t *mu) {
    owns access: mutex_use(mu);
    consumes guard: mutex_guard(mu);
    consumes state: type_of(access.payload);
    ensures result == 0;
}
```

The caller selects the permission. The associated type comes from its
authenticated initialization. Inside a unary helper the type stays abstract.
The helper can forward it with the guard. A helper that needs the fields
declares a concrete `mutex_use(mu, counter_state(p))`. An ordinary resource
can declare an association with an unconditional named child. The parser
indexes its family and argument positions by parent family and slot name.
`type_of(container.element)` reads only the selected parameters. The type
is available while the parent is folded. Using the child still requires
the proof to establish its ownership. See `mdtests/type_of_child.md`.
Generic resource instantiation resolves the family before projection.
In `mdtests/type_of_nested_child.md`, projecting `packet<int>`'s inner
envelope and opening it yields `ticket<Option<Option<int32>>>()`.

Resolve the projection in two steps.

1. At declaration time resolve the input binder and association to stable IDs.
   Reject unknown associations, dependencies on outputs and cyclic definitions.
   The input type must declare the association. Renaming the binder changes
   neither the dependency nor the transition.
2. At application time authenticate the selected input, then substitute its
   resource declaration and captured arguments into every dependent clause.
   Capture them once at entry, including for a consumed input. A projection
   carries no occurrence ID, observed fields or ownership. Check each actual
   instance against the resulting type by ordinary resource matching.

For example, lock with `u: mutex_use(&a->mu, counter_state(a))` produces
`counter_state(a)`. Unfolding, incrementing and folding can produce a different
instance of that type. Unlock accepts that replacement. Supplying
`counter_state(b)` requires establishing that the arguments agree. Even if
two mutexes protect the same type with equal arguments, their guards cannot
be exchanged. The type answers *what must be returned*. The acquisition
answers *which hold can be ended*.

Initialization derives the association from the selected folded input and
records it on the fresh lifetime. A use borrow inherits it. Destruction
projects it from the consumed lifetime before retiring the initialization.
Keep three cases distinct.

- **Known payload.** A typed permission exposes the authenticated type. A
  lifecycle owner can supply it through the usual checked borrow.
- **Opaque payload.** A separately checked unary helper cannot inspect the
  payload. Balanced calls may carry it abstractly with the hold and return it
  unchanged. Omitting a name cannot discard ownership or prove emptiness.
- **Empty payload.** Initialization without a deposit selects the empty
  assertion. Its transfer has no instance to bind. Preserve existing guard-only
  proofs. An explicit empty resource with its own identity still transfers
  normally.

### What a trusted transition contributes

A declaration describes the public transfer. A selected runtime rule justifies
it. Link the rule to the checked declaration by operation and formal IDs.
Only the trusted interface can introduce such a rule. A user writing the same
clauses must prove them. The rule and ordinary call machinery construct one
successor together. Applying a postcondition after the rule has already minted
its outputs would duplicate ownership.

| Ordinary call machinery | Synchronization rule |
| --- | --- |
| Check argument types, storage and named transfers. | Establish a fresh initialization and retain its storage dependency. |
| Instantiate the state type and bind the produced instances. | Establish a fresh hold and expose the protected instance with valid observations. |
| Check the folded replacement and consume the selected inputs. | End that exact hold, deposit the replacement and forget released memory. |
| Bind the returned storage and state. | Require complete recovery of use authority and retire the initialization. |

Keep the existing release-time memory effect. Derive the footprint while the
releasing thread still owns the payload. A helper summary must preserve the
same forgetting at its call effect point. Acquiring a fresh instance cannot
make an old read current. A projection alone never authorizes depositing a
borrow, extending a storage lifetime, or manufacturing a guard.

## Threads as deferred calls

Consider two successful calls of the same worker followed by joins in reverse
order. Each call has its own inputs, entry observations and eventual outputs.
The parent may use the second result after the first join. It still owes a
join for the first child. A contract indexed just by worker name, argument
address or handle slot cannot express this distinction.

In `src/kernel/functions.rs`, `suspend_verified_worker` prepares the worker
through ordinary verified function application. A deferred application
keeps its checked resource partition even when the worker takes no inputs.
Passing a pointer alone then grants no memory access, and the parent can
update its cell while the worker runs (`mdtests/worker_empty_input.md`).
In `src/kernel/threads.rs`, `PreparedThreadCreate::success_as` adds one
`Resource::Completion` to the parent’s resource context. The handle word
contains the fresh creation ID. The ordinary authority table binds an
optional name to this exact owned occurrence. The thread ledger retains
the suspended application by creation ID, including termination evidence,
captured arguments, outstanding loans and the checked outputs. This record
alone cannot authorize a join.

While the status is undecided, keep the exact frame left after reserving
the worker inputs. The success branch adds the completion to this frame.
The failure branch starts with the original caller resources. A declaration
between the call and the test is replayed on each outcome. Both outcomes
publish their changes from the common pre-create resources so an indexed
read can still use an alias of a local (`mdtests/completion_delayed_alias.md`).

A direct join takes the selected occurrence. A verified collecting call
uses the same input partition as other contracts. Both paths then recover
the deferred result in the current parent. Checking a copied argument may
use an established handle equality. Lowering keeps the written argument.

The handle identifies the invocation. Ownership of its completion authorizes
collection. Copying the handle leaves exactly one right. Reusing the output
slot cannot retarget an earlier right.

| Outcome | Effect on the parent |
| --- | --- |
| Create returns zero | Store the handle, transfer the worker's inputs, retain the parent's shares and produce one completion right. |
| Create returns nonzero | Leave task ownership and earlier children unchanged, issue no right and forget the old contents of the handle slot. |
| Join succeeds | Consume the matching right, return that child's loans and apply its checked output delta and postconditions once. |

The [interface](../reference/library/index.md#pthread-contracts) uses
`if result == 0` to guard creation's output. At a call the proof may select
`child` in the ordinary output pattern. The status split guards *ownership*
of that output. Keeping the spelling in scope is harmless on the failure
path, where the parent owns no such right. A join uses the saved call
without evaluating the worker again. Its status and the worker's return
value are distinct. At the collecting call `R`, `R.result` names the status
and `R.completion.result` names the worker's C return. A verified helper
keeps its own C return type, including void. For multiple workers,
`R.completion(i).result` indexes the consumed completion inputs from zero
in declaration order, independently of the helper's join order. Worker
returns remain available even if the C code discards them.

Keep the return with the facts that mention it. The verified call constructs
`WorkerReturn` once, and the suspended call holds it until collection. The successful
path records the values at the same source call, including at a verified
collector. The recorded call table copies or replaces them together.
Branch intersections keep only the slots on which both paths agree. Raising
a pointer uses the recorded address and collection index. It needs neither
a traversal of prior calls nor an equality such as `result == p` to recover a
spelling. No launch or preserving helper publishes this result, and the
projection creates no program point or memory permission.

For example, the worker in `examples/concurrency-fork-join/fork_join.click`
consumes an output range and produces a folded `filled_range`. In the
following transfer sketch, `A` and `B` stand for disjoint jobs. The table
tracks only their output resources and completion rights.

| Program point | Parent owns |
| --- | --- |
| Before either call | Writable ranges A and B |
| Create A succeeds | Completion A and writable range B |
| Create B succeeds | Completion A and completion B |
| Join B | Completion A and `filled_range` for B |
| Join A | `filled_range` for A and `filled_range` for B |

If create B fails, the parent instead keeps completion A and writable range
B. It can fill B itself while A runs. Joining A must preserve those writes.
A helper that accepts only a C handle cannot justify either join. Its
contract must also receive the corresponding completion.

Two general contract operations are needed here.

1. **Choose transfers by result.** Evaluate the C arguments once and check
   the worker preconditions and writable, disjoint handle slot before the
   call. Until the status is known, allow only effects valid in both outcomes.
   A named success output becomes usable only on the success path. Preserve
   changes to unrelated locals made before the branch. Failure of a second
   create never cancels the first.
2. **Defer and collect a checked invocation.** Use ordinary worker contract
   application to prepare the transfer. On success reserve the child's
   resources and withhold its postconditions. At join apply the selected
   delta to the *current* parent. Restoring the creation-time snapshot would
   undo intervening parent writes and could resurrect another child's loans.
   Keep shared observations subject to interference. Recovering all shares
   permits destruction but proves no particular final counter value.

### Launching, preserving and collecting a completion

In `mdtests/completion_helpers.md` the launch and
join helpers choose their own binders. The launch helper names the deferred
call. The collecting helper needs just the handle parameter and its right.

<!-- verified-example: mdtests/completion_helpers.md -->
```click
    if result == 0 {
        produces pending: completion(*out, worker(job));
    }
```

<!-- verified-example: mdtests/completion_helpers.md -->
```click
    consumes task: completion(h);
    ensures result == 0;
```

The kernel checks the statements in each helper. An independent proof of
a launcher records the declared slot, worker and argument at entry. A
checked suspension supplies a fresh status for that application. All
returns must equal that status. This covers a saved local and a zero return
on a proven success branch (`mdtests/completion_launch_branch.md`).
At the call site the parent supplies the worker inputs and receives the
two ordinary create outcomes.

A preserving helper uses `owns right: completion(h)`. Its body receives
the unit and must return it. A collecting helper takes `consumes`. Its body
must discharge the corresponding abstract join obligation on every
returning path, directly or through a verified collector. Only the parent
has the actual worker’s resources and return value. In
`mdtests/completion_nested.md` the collector writes another cell and calls
a second helper. The caller gets both the write and the worker’s result.
`mdtests/completion_multiple.md` preserves one child while collecting another.

The right can be folded into a resource, preserved and unfolded
(`mdtests/completion_package.md`). While hidden, even a previously
bound name cannot authorize collection (`mdtests/completion_folded_join.md`).
The suspended worker still counts at loop boundaries and function exit.
The [runtime restrictions](https://github.com/clicklang/click/blob/master/src/languages/c/modeled_pthread_spec.md)
include a direct verified worker, null attributes, a null join
result slot and a unique joining parent. A direct launch can use a
worker declared `diverges` when the spawner and any collector also
allow divergence. Launch summaries require a terminating worker.
Only creation guards a new
completion on its status. A launch summary has no additional resource
effects. There is no progress or deadlock guarantee.

## Migration and acceptance tests

1. **Shared binders.** The parser builds the runtime declarations once in
   `src/surface/parser/transfers.rs`. Both call paths use
   `FunctionContractInterface::explicit_call_bindings`. The parser tests
   rename inputs and outputs and reject invalid dependencies, signature
   changes and transfers incompatible with the selected operation.
2. **Acquire and release.** The original typed and unary helpers coexist
   with `mdtests/type_of_abstract_forwarder.md`. The caller may replace
   the folded instance. `mdtests/type_of_input_transfer.md` exercises the
   same type projection outside the mutex protocol. The expansion tests
   replay the explicit selections with search disabled.
3. **Lifecycle.** `mdtests/named_memory.md` uses named memory in ordinary
   functions. `mdtests/named_storage.md` selects the returned storage for
   another initialization. `mdtests/type_of_lifecycle.md` carries a
   replacement through destruction and then uses an empty mutex.
4. **Deferred calls.** The unchanged unnamed regressions include
   `mdtests/modeled_pthread_second_failure_requires_join.md`,
   `mdtests/modeled_pthread_copied_handle_join_twice.md` and
   `mdtests/modeled_pthread_two_create_reverse_join.md`.
   `mdtests/completion_reverse.md` selects the two names explicitly.
   `mdtests/completion_wrong_handle.md` and `mdtests/completion_failed_create.md`
   reject mismatched selections. `mdtests/completion_across_loop.md` carries
   the right through a loop. The kernel scaling test measures one join
   with 1, 4 and 16 other readers of the same cell in the gate. The
   nightly test applies the same checks with 1, 16 and 256 other readers.

## Ordinary contracts determine the proof interface

The public name of an output comes from its contract. If the contract
says `produces item: R`, a proof can say `let { item: x } = step(...)`.
The caller chooses `x`. The C result has a separate slot.

The standard runtime contracts choose the names below. User-defined contracts
may choose different binder names for the same resource types.

| Contract binder | Resource | Meaning |
| --- | --- | --- |
| `lifetime` | `mutex_live(mu)` | Exclusive lifecycle authority for one initialization, including responsibility for destruction. |
| `access` | `mutex_use(mu)` | Permission to use that initialization while its lifetime is guaranteed. |
| `guard` | `mutex_guard(mu)` | Ownership of one particular acquisition. |
| `state` | The user-defined protected resource | Ownership of the protected data and its currently observed values. |
| `child` | `completion(h)` | The right to collect one successful invocation and recover its outputs. |
| `storage` | Existing exclusive memory authority for the mutex representation | Storage consumed by initialization and recovered by destruction. |

The last row uses the ordinary memory clause `storage: *mu`. It requires
one selected owned segment covering the representation. A caller can also
leave that selection implicit.

## The invariant association

An *invariant* is the assertion that must hold whenever the mutex is unlocked.
A `state` instance owns resources satisfying that assertion. For example,
`counter_state(counter)` specifies the family and arguments of the protected
resource. Its observed fields belong to a particular instance.

The unary `mutex_live(mu)` and `mutex_use(mu)` forms retain this association
internally. An independent helper can use `mutex_use(mu, counter_state(p))`
to describe a payload it will inspect. See
[Resource arguments and mutex associations](resource-parameters.md).

## The four runtime contracts

The [interface](../reference/library/index.md#pthread-contracts) gives
the declarations. In this table `P` stands for the associated resource
assertion. If initialization deposited nothing, `P` is empty and there
is no separate `state` transfer.

| Operation | Required inputs | Produced outputs |
| --- | --- | --- |
| Initialize | Consume `storage` and folded `state: P`; require alignment and valid initialization arguments. | `lifetime`; the protected state is placed under the mutex. |
| Lock | Preserve `access` for this initialization. | A new `guard` and freshly observed `state: P`. |
| Unlock | Preserve `access`; consume the matching `guard` and restored folded `state: P`. | No new resource. |
| Destroy | Consume `lifetime`; require every use borrow recovered and no outstanding acquisition. | `storage` and folded `state: P`. |

### Initialization

When depositing a resource, the caller must own the folded state matching its
checked resource declaration. Initialization establishes the association from
that input and the selected mutex, and gives it a fresh initialization identity.
A resource definition or an association alone supplies no ownership. An
ordinary resource needs no mutex-specific member to be associated. Typed use,
acquisition, release, and helper calls retain and check that authenticated
association.

Consuming storage removes ordinary write authority over the initialized mutex
representation. It does not consume ownership of the surrounding allocation
or unrelated fields. The lifecycle resource retains the storage dependency;
it cannot outlive the allocation or local object containing the mutex.

A named segment selects its exact owned occurrence at initialization.
Destruction can bind the returned storage under a new name. While the
mutex is live, exclusive ownership of those bytes is unavailable. This keeps
every write and every transferred footprint off them, in this thread and in
any thread the mutex is shared with. A worker writing protected memory reached
through a pointer into another object therefore needs no separation premise
(`mdtests/mutex_protected_pointer_write.md`), and a contract input's mutex
storage is not checked against the body's writes. Freeing or reallocating the
allocation, and a store or call that needs the bytes, report the live mutex
rather than the missing ownership.

Automatic storage is owned by its scope rather than by a resource, so there
is nothing to consume. Its initialization keeps a write reservation in the
ledger instead, which refuses stores and transferred footprints that may reach
it. No resource can be folded over automatic memory, so a deposited protected
resource cannot carry it either. Allocation-lifetime protection, retirement
refusals, and scope-end checks are unchanged for both kinds.

### Acquisition

The guard records a fresh acquisition of this initialization. The state grants
payload ownership; the guard by itself does not grant access to the payload.
The pair carries a checked association with the same protocol and acquisition.

Observed fields are fresh on each acquisition and constrained by `P`. Earlier
observations remain descriptions of earlier states, not facts about current
memory. Reusing a local name must not reuse an old observation identity.

The use permission survives the call. The guard retains a lifetime dependency
until release, so returning from the lock call or an acquiring helper does not
make the initialization destroyable. This escaping dependency is part of the
contract transfer, not a source-level continuity witness.

### Release

Release requires the actual acquisition authority and a restored folded
instance of the associated assertion. Values may have changed while held;
they must satisfy the resource's invariant when returned. A same-address guard
from another acquisition, or a same-family state for different parameters,
cannot substitute. Outstanding payload borrows must end before release.

Folding a wrapper around the guard does not release the mutex. The wrapper
must expose the required authority through ordinary resource operations.
Likewise, renaming a local binder has no effect on acquisition identity.

### Destruction

Lifecycle authority is exclusive. All borrows and guard holds must be discharged
before it can be consumed. Destruction returns the protected resource and raw
mutex storage; freeing the allocation is a separate operation.

If the mutex has been shared, destruction cannot revive the values originally
supplied at initialization. Its returned state is constrained by the invariant
and any separately established guarantees, not by stale observations.
Reinitializing the same address creates a different initialization.

An empty mutex follows the same protocol with the empty protected assertion.
There is no payload ownership to expose. The empty assertion has no
instance binder. A declared resource with an empty body remains an instance.

## Call syntax follows from those contracts

With an available named use instance `u`, ordinary named input and output
transport follows the library declaration.

```text
let { guard: g, state: s } =
    step(pthread_mutex_lock, { access: u });

// Unfold s, verify the C operations, and restore the folded state.

step(pthread_mutex_unlock, {
    access: u,
    guard: g,
    state: s
});
```

The input map names owned resources. The output pattern names produced
occurrences. The interface supplies the formal names `guard` and `state`.
The C result has its own slot.

For initialization, `owns bytes: *p` names an ordinary segment. This
excerpt from `mdtests/named_storage.md` shows the same returned storage
selected again.

<!-- verified-example: mdtests/named_storage.md -->
```click
    let { lifetime: live } = step(pthread_mutex_init, { storage: bytes });
    let { storage: released } = step(pthread_mutex_destroy, { lifetime: live });
    let { lifetime: second } = step(pthread_mutex_init, { storage: released });
```

For a typed deposit, `mdtests/type_of_lifecycle.md` names the state when
the mutex is destroyed. Both storage and state can be selected in the same
output pattern. The use borrow from a named lifecycle selects that exact
initialization. An exported guard keeps the borrow outstanding.

## Preserving, replacing, and packaging resources

An ordinary helper with `owns guard: mutex_guard(mu)` preserves that acquisition.
Unlocking and relocking cannot satisfy that promise. A helper that replaces an
acquisition must consume an input guard and produce a new output guard, just
as it would replace any other resource occurrence.

A wrapper can own both a guard and protected state. A verified helper can
produce or consume that wrapper with the same lifetime requirements as a
direct guard. Lifecycle and use inputs still have to be preserved. Folding
only packages resources the thread already owns. All acquisition, release
and lifetime effects come from the protocol operations.

The selected runtime supplies the default contracts. User-defined helpers can
use the same clauses and binding machinery. Trusted code remains responsible
for the actual mutex transition, fresh identities, interference, and storage
effects; it must not bypass ordinary resource input/output validation.

The modeled runtime assumes that valid mutex operations and joins succeed.
Creation can fail, so its contract guards the completion with the return
status. A future try-lock operation would need a similar condition on both
the guard and the state. The model gives no deadlock or scheduling guarantee.

## Failures should name the missing requirement

Missing authority should use existing Click resource terms:

```text
Requires owns mutex_use(mu)
Requires owns mutex_guard(mu)
Requires owns counter_state(counter)
Requires owns mutex_live(mu)
```

An association mismatch should identify the supplied authority and its
protected resource, alongside the required resource such as
`counter_state(counter)`. Matching by address must not suppress this failure,
and a separate description argument must not be offered as a repair.

Where a supplied occurrence is incompatible, identify it and its source: the
required entry guard versus the newly acquired guard, or the lifetime whose
borrow remains outstanding. Do not invent a `not_held` fact just to phrase a
protocol failure as a missing proposition. Report the outstanding resource or
borrow and its source location. Distinguish an unsupported contract form from
missing ownership.

The checker may track generations, receipts, and borrow identities internally.
Ordinary diagnostics should name the relevant Click resources and binders,
not expose those implementation structures.

## Current boundary and implementation sequence

`ThreadRuntimeBinding::declare` links the lowered contract to the selected
transition. Runtime declarations cannot run as opaque extern contracts. A
projection names a formal binder ID. The application retrieves the family and
captured arguments from the selected occurrence. The transition establishes
the actual ownership and records the acquisition or initialization.

<!-- verified-example: mdtests/type_of_lifecycle.md -->
```click
    let { lifetime: live } = step(pthread_mutex_init, { storage: bytes, state: before });
    let { guard: g, state: prior } = step(pthread_mutex_lock, { access: live });
```

For an empty mutex, initialization has no state input:

<!-- verified-example: mdtests/mutex_helper_transfers_unary.md -->
```click
let { lifetime: lifetime } = step(pthread_mutex_init);
```

An omitted state input initializes an empty mutex; it does not infer or deposit
an owned resource from any declaration.

The kernel applies those maps and binds the output to the actual
owned initialization. Named preserving `owns life: mutex_live(mu)` and
`owns g: mutex_guard(mu)` helpers are implemented. Names select exact authority;
they have no fields or body to unfold. Checked preserving calls reconnect each
name only to the same returned authority. Old lifecycle names fail after
destruction and reinitialization at the same address.

Direct unary preserving `mutex_use` contracts support balanced opaque
lock/unlock, exposing no protected state. Named use inputs are supported:
`owns access: mutex_use(mu)` accepts an explicit named use or lifecycle authority.
The call borrows the selected authority, binds a scoped callee use permission,
and restores the caller's original authority and name after checked recovery.
Nested reborrows select the same exact source; matching only the mutex address
cannot substitute a sibling permission.

Typed permissions also identify the protected resource with
`mutex_use(mu, counter_state(p))`. Their runtime acquisition returns a fresh
state, and release accepts a restored replacement instance of that same type.

At unlock the thread forgets the memory the released instance owns. The
runtime derives the footprint before the thread gives it up. A verified call
uses the ordinary write effects of its consumed inputs, evaluated at entry.
This matters when one of those inputs owns both a pointer cell and the
memory reached through it. A later write to the pointer cannot hide the old
footprint. If the footprint cannot be named, the call forgets everything
outside retained ownership. See
`mdtests/a_helper_released_pointer_footprint_stale_read_is_rejected.md`.

An opaque acquisition starts with no cached observations of protected
memory. For a concrete mutex a call opening the escrow also invalidates the
old escrow's footprint at the call's effect point. The verifier mints fresh
model fields for returned instances by the ordinary output rule. Protected
resources may have named children and memory-dependent footprints.
Matched, conditional, recursive and witness-bearing protected definitions
remain unsupported for typed acquisition.

### Acquiring and releasing helpers

A verified helper can expose those transfers in an ordinary contract:

<!-- verified-example: mdtests/mutex_helper_transfers.md -->
```click
void acquire(struct counter *p) {
    owns access: mutex_use(&p->mu, counter_state(p));
    produces guard: mutex_guard(&p->mu);
    produces state: counter_state(p);
}

void release(struct counter *p) {
    owns access: mutex_use(&p->mu, counter_state(p));
    consumes guard: mutex_guard(&p->mu);
    consumes state: counter_state(p);
}
```

The `mdtests/mutex_helper_transfers.md` executable example includes their
proofs, nested wrappers, and callers. It uses ordinary named call maps:

<!-- verified-example: mdtests/mutex_helper_transfers.md -->
```click
let { guard: acquired, state: contents } = step(acquire, { access: permission });
step(release, { access: permission, guard: locked, state: contents });
```

The output names belong to each contract. A wrapper may rename them, and its
proof may name the actual acquisition differently from its declared output.
Neither renaming nor a `produces` clause creates authority. The acquiring body
must establish the real acquisition and the owned protected state. The
releasing body must discharge the acquisition's lifetime hold by unlocking;
dropping its visible guard resource does not establish `consumes`.

Each consumed or produced guard depends on one preserved `mutex_use` for
the same mutex expression. Both must be unconditional. The guard may be
an ingredient of a larger resource. For example, `take` can return the
following resource to a caller that needs to update the counter.

<!-- verified-example: mdtests/mutex_guard_package.md -->
```click
resource holding(obj: struct counter*) {
    field value: uint32;
    owns mutex_guard(&obj->mu);
    owns obj->value;
    fact obj->value == value;
}
```

In `mdtests/mutex_guard_package.md`, `take` declares
`produces packed: holding(c);` and `give` declares `consumes h: holding(c);`.
Both preserve `mutex_use(&c->mu, contents(c))`. Opening the returned
instance exposes the acquisition, writable field and value fact. The
caller can fold a replacement around the same acquisition after the write.

At contract construction the verifier substitutes each resource's
parameters along the ownership path, including named children. It records
the outer clause index against each selected use. A match, conditional
body, recursive definition, model field or memory read cannot select a
guard for transfer. A guard cannot occur twice in one section, even if one
copy is direct. The ordinary call partition moves each outer occurrence
once. It also checks all other ownership, independent of how the helper
packages the protected state.

At independent entry a consumed guard already holds its use share. Returning
a guard requires a live acquisition on the exact input share and initialization.
Every other use must be recovered normally. A preserving `owns guard`
promise requires the original acquisition. Consuming a guard and producing
one on the same use instead requires a new acquisition. Neither operation
can substitute a sibling share at the same address.

At a synchronous call the selected owner or share backs the guard's lifetime
hold across the call. The protocol ledger accounts for the holds and mutex
storage effects. The ordinary call partition accounts for ownership. In
particular the verifier never grants an extra folded instance just because a
guard crosses the boundary. If one consumed instance has exactly the
deposited type, the next unnamed lock or destroy can continue its binder.
Only the name carries over. The helper may have replaced every field.

For a preserved guard, permission, lifetime or completion, a caller's name
follows the checked input occurrence even when the callee leaves that input
unnamed. A reborrow restores the name on the caller's original authority.
An equal resource reintroduced elsewhere cannot revive the name.

* `mdtests/mutex_unlock_named_child.md` passes a folded instance with a
  named child to an extracted unlock.
* `mdtests/mutex_guard_package_fieldless.md` returns a fieldless package
  from its open ingredients. As for other resources, a call that consumes
  the package requires the folded input. See
  `mdtests/mutex_guard_package_open_input.md`. The package's value facts
  also have to hold, as `mdtests/mutex_guard_package_output_fact.md` checks.
* `mdtests/mutex_guard_package_preserved.md` opens and restores a guard
  without permission to release it.
* `mdtests/mutex_guard_package_pair.md` moves two guards in one instance.
  Its named children use the same definition with different arguments.
  Each guard holds its own use share.
* `mdtests/mutex_guard_package_requires_relock.md` rejects a new instance
  around the input guard when the contract promises a new acquisition.
* `mdtests/mutex_guard_open_payload.md` passes just the writable field.
  The first helper unfolds the instance and the second folds the replacement.
* `mdtests/mutex_guard_handoff.md` replaces one guard, then hands off to
  another mutex alongside a view and a third use borrow.
* `mdtests/mutex_guard_implicit_unlock.md` alternates verified and runtime
  operations. With no explicit input name, unlock can continue the acquired
  instance or take the single owned instance of the right family and arity.
  It still checks the captured arguments. An independent view must be
  separate from the released footprint.
* `mdtests/mutex_guard_ordinary_clauses.md` transfers an unnamed guard next
  to a conditional memory output. The caller proves that unlocking preserves
  the value the function wrote.
* `mdtests/mutex_guard_two_payloads.md` projects two deposits of the same
  family from different permissions. The binder identities determine which
  arguments to use even when the clauses are reordered. The caller also
  releases and reacquires one guard while retaining the other.

A unary `mutex_use(mu)` with no payload projection can transfer a guard for
an empty mutex. A typed mutex requires a concrete type or the projection
below. All these transfers stay on the same thread.
`mdtests/mutex_guard_worker_boundary.md` and
`mdtests/mutex_guard_package_worker_boundary.md` reject attempts to return a
worker's acquisition to the parent through `pthread_create`.

Creating a worker splits a use share from the parent's `mutex_live` or
`mutex_use`. The parent may lock with the retained share. Joining ends that
worker's scope and merges the returned share with available siblings. The
last join restores the original owner or input share. The worker's use
does not leave an extra fact in the parent frame.
See `mdtests/modeled_pthread_lock_after_join.md`.

A collecting call can return a guard for that same mutex. The guard and
the parent's proof name follow the exact share exchanged by the join.
Partial recovery keeps the hold on the joined share. When the parent gets
its `mutex_live` back, that owner backs the acquisition directly. The guard
keeps its epoch throughout, and destruction still requires unlock.
`mdtests/mutex_guard_collect_worker.md` covers both kinds of caller and
a helper that consumes a guard alongside a completion.

A releasing helper can modify the payload and deposit a replacement instance.
Its summary must forget earlier field and memory observations consistently
with that mutation. Acquiring again does not recover an old value merely
because the proof reuses a resource type or name.

### Entry values of shared memory

A function that owns a `mutex_use` or a `subscriber` at entry, directly or
inside a resource, may not use the value of memory it neither owns nor views
then. Other threads may write that memory until the function acquires it, so
the entry value says nothing of the acquired one. The rule covers `requires`,
`old(...)`, `at(...)` any point but `function.exit`, and what predicates, pure
functions and clause addresses read. Naming an address reads nothing, so
`separate(memory(c->value), memory(c->mu))` is accepted, while
`memory(c->data[0..1])` reads the pointer `c->data`. Constants of static storage
need no cover.

The check runs on the function's entry state, so any spelling of a held cell
is covered, under the guards and quantifier bounds the read is made under. In
an `ensures`, a guard or bound counts only if everything in it has its entry
value or is the integer `result`: `k < old(*n)` counts and `k < *n` does not.
Nothing is searched. An index bound holds if it is known as written, or if one
guard or required comparison says it with its terms moved, or says more:
`k < n - 1` and `k + 1 < n` each bound `p[k + 1]` in `p[0..n]`. State any other
bound as a guard, with `defined(...)` if the index may overflow:
`0 <= i and i < n and defined(n - 1 - i) and 0 <= n - 1 - i and n - 1 - i < n
implies p[n - 1 - i] == 0`. A comparison is exact but a range's
unsigned end may wrap, so `p[0u32..u + 1u32]` covers `p[u]` only beside
`u + 1u32 <= 4294967295u32`. An index through an equal pointer (`q == p + 3`,
`q[-1]`) and a guard inside a predicate are not followed. A value at a program
point inside the body is always refused.

A function that needs a protected value can own or view the memory at entry,
take the protected resource and name its field, or state the fact in the
resource. Proof bodies need no such rule: each release forgets the protected
memory, so only a contract can carry an entry value out.

* `mdtests/mutex_contract_states_an_entry_value_rejected.md`
* `mdtests/mutex_contract_requires_an_entry_value_rejected.md`
* `mdtests/mutex_contract_with_a_wrapped_right_states_an_entry_value_rejected.md`
* `mdtests/publication_contract_states_an_entry_value_rejected.md`
* `mdtests/mutex_contract_states_a_value_it_holds.md`
* `mdtests/mutex_loop_locks_on_every_pass.md`
* `mdtests/mutex_loop_keeps_no_value_across_passes_rejected.md`

### Remaining boundary

A helper can forward `type_of(access.payload)` once per transferred guard
in the same direction. Its body uses the opaque permission and its caller
instantiates an ordinary instance clause from the selected authority. A
relock forwarding the type projects both the input and the output. See
`mdtests/type_of_abstract_forwarder.md`. Lifecycle creation and retirement
still belong to the runtime. Direct `pthread_mutex_t *` parameters work in
`mdtests/mutex_helper_transfers_empty.md`.

The acceptance boundary includes independently checked bodies and call
certificates, missing lock/unlock rejection, stale acquisition and observation
rejection, and refusal to destroy while acquisitions or use borrows survive.
Preserve existing C as the regression boundary. Do not rewrite C into a more
convenient proof shape.

Exact shared-counter accounting, richer protected-resource composition, and
atomic publication remain separate work in the concurrency roadmap.

## Ordinary memory helpers under a held lock

A synchronous helper may receive memory exposed by unfolding the protected
state, using an ordinary `owns` or `views` contract. It need not receive the
mutex guard when it does not perform a mutex operation. Argument binding and
summary recovery preserve the caller's protocol ledgers, including folded
guards and opaque acquisition receipts. A live mutex's storage is owned by no
one, and automatic storage stays reserved, so absence of a protocol clause does
not authorize reinitialization or raw writes to a live mutex.

The worker admission restriction remains separate: this change does not relax
suspended-worker protocol transfer or stateful population confinement.
`mdtests/mutex_population_body_helper.md` and
`mdtests/mutex_guard_frames_ordinary_call.md` exercise ordinary helper framing.


## Authority-bearing controls

A mutex protecting a population protects an ordinary control that owns the
population's authority; no mutex rule refers to populations. The control
declares a
proof field so that it is a named instance, which the initialization `state`
binder requires:

<!-- verified-example: mdtests/authority_mutex_control_deposit.md -->
```click
resource control(obj: struct object*) {
    field refs: int32;
    owns obj->refs;
    owns authority(reference(obj));
    fact obj->refs == refs;
    fact refs == count(reference(obj));
}
```

The creator establishes the authority, folds the control, and deposits it at
initialization. Locking returns the same control with the acquisition guard.
Inside the critical section the returned authority permits member changes and
count observations. Unlocking requires the control folded again under the
deposited binder, with its facts true at the current population total.
Destruction returns the control.

While the control is in the mutex, its authority is in no thread's resource
context. A member held outside the mutex therefore grants no count
observation, and no thread can change the population. Locking a different
mutex returns no control, and an earlier initialization's lifetime cannot
destroy a later one. The same control also works sequentially with no mutex.

The regressions are `authority_mutex_control_deposit.md`,
`authority_mutex_control_sequential.md`,
`authority_mutex_control_unlock_open_rejected.md`,
`authority_mutex_control_bad_increment_rejected.md`,
`authority_mutex_member_alone_rejected.md`,
`authority_mutex_control_wrong_mutex_rejected.md`,
`authority_mutex_control_stale_initialization_rejected.md`, and
`authority_control_instance_duplicate_authority_rejected.md`.

A guard transfer can accompany an authority-bearing control. Moving the
control as an ordinary resource leaves the population unchanged. The other
clauses still have to satisfy the population rules. Each acquisition returns
a fresh instance whose fields are unknown. The control's facts tie it to the current
population total, so a count observed before an earlier critical section
remains historical. The regressions are `authority_mutex_control_helpers.md`,
`authority_mutex_control_helper_stale_count_rejected.md`,
`authority_mutex_control_helper_missing_state_rejected.md`, and
`authority_mutex_control_helper_wrong_mutex_rejected.md`.

A helper's own proof may also open the control it acquires. The typed lock
enters the control's population into that proof with a fresh total, bounded
below only by the members the helper already owns and carrying no creator
right. A checked release allows another acquisition of the same unary
population. As with a shared payload, the new total has a fresh identity.
The ledger retains the original member balance for checking the helper's
net effect and uses the balance at the latest acquisition for count reads.
An earlier total remains available at its own lock exit.
Under that authority the helper may observe the total and use `create`
or `destroy` to change membership.

A contract can preserve several typed `mutex_use` permissions and move
ordinary resources alongside them. For each protected population it can
declare one unconditional unit `consumes` or `produces` clause. A retain can
consume `permit(obj)` and produce `reference(obj)`. A helper that operates on
two objects can consume one reference to each. The transfer rule records
member clause indices using the authorities in the protected controls.
It leaves companions such as `owns ticket()` to the ordinary resource rules.

At return the body must account for every acquired population, including
one with no declared change. The family and arguments identify the exact
population. Its checked change must agree with the declaration, so a death
left unspent, an undeclared birth, or a change to a different object fails.
An assumed contract cannot authorize these changes.

At a call the consumed reservation supplies the input member. The checked
output occurrence supplies a produced member, which can depend on `result`.
An explicit pointer equality such as `ensures result == obj` can identify
the anchor of `produces reference(result)`, even in a wrapper that holds
only a typed use. This also works with a direct authority in
`authority_member_returned_anchor.md`. The binding requires a unique
pointer alias with matching type. Numeric address equality is insufficient
and the permission to change membership still comes from the authority.
The call borrows the corresponding ledger authority for the exchange and
returns it to the mutex.

The regressions are `authority_mutex_control_helper_open.md`,
`authority_mutex_locked_release.md`,
`authority_mutex_locked_release_both.md`,
`authority_mutex_locked_release_duplicate_rejected.md`,
`authority_mutex_locked_member_result.md`,
`authority_mutex_locked_member_result_mismatch.md`,
`authority_mutex_locked_release_unspent_rejected.md`,
`authority_mutex_locked_release_other_population_rejected.md`,
`authority_mutex_locked_release_stale_rejected.md`,
`authority_mutex_locked_undeclared_birth_rejected.md`, and
`authority_mutex_locked_reacquire.md`.

A locked helper may also run as a `pthread_create` worker, and several may be
outstanding at once. Create lends no authority; each worker's declared change
applies at its join, and the parent cannot count the population until then
(the [worker authority protocol](worker-authority-protocol.md#workers-that-lock-the-populations-control)).
The regressions are `authority_mutex_locked_workers.md`,
`authority_mutex_locked_workers_reverse_join.md`,
`authority_mutex_locked_workers_parent_lock.md`,
`authority_mutex_locked_workers_pending_count_rejected.md`,
`authority_mutex_locked_workers_stale_rejected.md`, and
`authority_mutex_locked_workers_destroy_before_join_rejected.md`.

A proof that holds only a typed `mutex_use` share may call a locked helper.
The call enters each previously unknown population with a fresh total
bounded below by the members in the checked input partition. The enclosing
proof must account for the calls' changes at its own exit.
`examples/shared-refcount` uses this rule for a retain with a cap on
references that bounds the increment.
