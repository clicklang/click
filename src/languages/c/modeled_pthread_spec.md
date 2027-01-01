# Modeled pthread create/join, mutex, and publication specification, version 16

This trusted specification is an explicit assumption of a conditional Click
client proof. It does not certify an operating system's pthread implementation.

- `pthread_create` evaluates its arguments once. With null attributes and a
  direct verified worker, a zero result creates one joinable child,
  transfers the worker's checked task resources, and stores a handle in the
  caller's authorized output slot. A nonzero result creates no child and leaves
  those task resources with the caller. The output slot is unspecified on
  failure. The parent cannot use the worker's returned resources or
  postconditions before a checked join.
- `pthread_join` accepts a live handle for this parent's unique joinable child
  with no detach, cancellation, competing join, or self-join. A worker must
  have exact termination evidence unless the worker and the spawning
  function both declare `diverges`. In that case join may block forever.
  A returning join succeeds, consumes the one completion right, and makes
  that child's checked output delta and postconditions available. The
  initial binding requires a null result slot.
- Handles are C values associated with an unforgeable creation identity.
  Copies preserve that identity but never duplicate its completion right.
  Integer representations alone grant no thread authority.
- `pthread_mutex_init` with null attributes and a selected folded, exclusive
  resource succeeds and deposits that resource in the mutex; initialization
  is what associates the resource with this mutex. No resource inside it may
  have a `views`: a later critical section could store a borrow there that
  outlives its lender's call. This model treats the mutex bytes as
  opaque and creates one exclusive `mutex_live` resource for this initialization.
  Initialization without a selected protected resource creates that owner too.
  Both forms require the complete 40-byte writable storage and 8-byte alignment.
  Local automatic objects provide implicit ownership within their live bounds;
  other storage requires an ordinary owned memory range. A stable view cannot
  authorize initialization, and an active storage borrow prevents it. Initialization
  forgets previous values of the mutex bytes while preserving disjoint memory.
- `pthread_mutex_lock` requires the current initialization's available
  `mutex_live` owner or a checked owned `mutex_use` borrow for that initialization.
  It succeeds for an unlocked mutex and gives
  the current path its escrowed resource. `pthread_mutex_unlock` succeeds only
  when an owned instance of the authenticated protected resource type has been
  folded and returned to escrow.
  `pthread_mutex_destroy` succeeds only for an unlocked initialized mutex,
  consumes its `mutex_live` owner, and returns its protected resource to the caller. These calls do not branch on a failure
  status under their checked preconditions.

A worker can reborrow a `shares` input of the spawning function. The
parent keeps the same opaque loan. Each atomic opening in either thread
samples the invariant anew. Only a unique matching input can supply the
worker, and the call checks the actual arguments. The scope cannot return
while any child remains outstanding. Join returns no second invariant.

The owner is separate from the guard: it implies neither heldness nor payload
access. Describing an initialized address grants no ownership. Folded owners
must be unfolded before lock or destroy; an old initialization's owner cannot
authorize either transition after reinitialization at the same address.

Typed worker inputs `owns access: mutex_use(mu, counter_state(p))` receive a
checked share of use authority. Creation lends the lifetime owner on the first
use, retains a parent share, and splits a separate worker share on each success.
Failure leaves the parent's authority unchanged. Join returns only that child's
share into the current borrow ledger. A guard on a reunited share follows that
exchange, including the return of the original lifetime owner. The acquisition
stays on the same thread and still requires unlock. Destruction requires every
share to return. Creation while the parent holds a guard remains outside this
profile.

Protected observations are fresh at worker acquisition and at concrete summary
calls. While workers remain, parent acquisition and release forget protected
observations consistently with the resource definition. This admits arbitrary
worker interference between critical sections without transferring the payload
to an unlocked parent. Shared worker effects currently require external storage.
The exact final value requires additional contribution accounting.
The current modeled ABI gives each mutex a 40-byte storage footprint. An
allocation overlapping any initialized footprint cannot be freed, reallocated,
or retired by a helper contract until the mutex is destroyed. Lock/unlock do
not release this dependency. Distinct storage can still be released. Abstract
preserving-guard contracts cannot yet retire allocations because their
lifetime dependencies are not represented by checked lifecycle inputs.

A function may preserve an input guard or return a guard it acquired on a
preserved use share. Each exported guard must be owned at return and keep
its own lifetime hold. Other local acquisitions must have been released.
An unlocked empty mutex currently has no general return obligation. Automatic storage, however, cannot expire
while it contains any initialized mutex: the mutex must be destroyed before
normal or abrupt scope exit, including function return. Folding its owner into
a resource does not remove this storage dependency. Unresolved symbolic mutex
storage conservatively blocks expiry when it might alias the local object.
Initialization now checks storage ownership, known lifetime expiry, read-only
storage, alignment, and stable borrows. Successful initialization reserves its
footprint against ordinary C stores, aggregate writes, call-result assignments,
and modular calls whose mutable footprint may overlap it. Another initialization
must also be separate. Unlocking or folding lifecycle ownership does not release
the reservation; destruction does. Missing separation reports `Requires separate(...)`.
Every checked mutex runtime transition may change its opaque bytes, forgets their
old values, and must respect active stable storage borrows.

Independently verified functions reserve the storage of assumed mutex
inputs, including those in folded resources. The reservation supplies no
authority and survives changes to the visible resource representation.
Unknown dependencies are conservative. These functions cannot initialize
or destroy an assumed mutex.

Lock through a use share produces a fresh guard and pins that share until
unlock. A typed use also gives out a fresh instance of the protected type.
Unlock consumes the exact guard and an owned replacement of that type.
An unrelated view can remain live if the release footprint is separate.
The released state cannot capture a borrowed view.

Synchronous guard transfers keep each acquisition on its original thread.
A consumed guard must match the selected initialization and use share.
The callee must discharge its hold. A produced guard requires a new hold
on that share. A preserved guard must return unchanged. Other resources
travel under the ordinary input and output clauses. They may include
pieces of the payload that the callee folds or unfolds. A helper that
forwards an opaque payload must project its type from the corresponding
use permission.

In the absence of a consumed guard, a use call may acquire and therefore
requires local availability. It must be separate from possibly aliasing
guards, including guards in entry wrappers. This gives no guarantee of
global availability, fairness or termination. Use calls invalidate the
opaque representation bytes and respect stable storage borrows.

The C client still owes its worker proof, creation failure paths, ownership
separation, parent access checks, and every source-level continuation. The
current checked C transition supports one unresolved creation at a time,
scalar local work and an owner-authorized store to disjoint external memory
before its status test, and a checked join after the status selects success.
Other intervening operations and additional pending creates are refused until
their guarded authority can be represented and checked.

The selected `library/c/pthread.interface.click` declares the six contracts.
Creation gives the parent one owned completion on the zero-status path.
Failure leaves every earlier right unchanged. Only the parent can collect
the completion. Joining by name or by handle requires and consumes the same
owned occurrence. A name or a copy of the handle cannot substitute for it.
The suspended application retains its loans and checked result while the
parent holds the resource, including across a loop or preserving call.

A launch helper must prove one suspension with the declared worker, argument
and slot and return its status unchanged. A collecting helper must join each
consumed completion on every returning path, directly or through a verified
call. Its own return value follows its contract. Each collection releases
the saved worker outputs into the current parent frame exactly once.

The ordinary call map selects a named owned occurrence. An explicit `storage`
input must own the entire mutex segment. At initialization an optional `state`
deposits a folded instance and determines the protected type of `lifetime`.
Without a deposit the assertion is empty. Automatic storage remains scoped
to the local object. Naming an output cannot create a separate memory owner
for an automatic object.

Lock borrows the selected `access` and produces a fresh `guard`. A known
payload can be taken under a fresh name. Unlock takes that guard and a
folded instance of the associated type. A replacement with the same family,
schema and arguments is valid. An opaque permission can forward the payload
without observing it. Destruction retires that initialization and returns
the storage and the current payload, when present. Reuse of the same address
cannot revive a retired lifetime or guard.

## One-shot release/acquire publication

The runtime also models one C11 protocol from Click's `<stdatomic.h>`
projection: one `atomic_int` flag that publishes one payload once. The
projection gives `atomic_int` the size and alignment of `int`; the operations
are declared with plain `int` arguments, and only Click's own declarations are
modeled.

- `atomic_init(&flag, 0)` takes `{ payload: P(args) }`, where `P` is a declared
  resource with a body and no fields. Neither `P`'s body nor a resource in it
  may have a `views`: publishing never gives `P` back, so the borrow would
  outlive its lender's call. It requires 4 bytes of explicit, writable,
  4-byte-aligned storage at `flag` and the constant value 0, consumes that
  storage ownership, and mints `publisher(&flag, P(args))` and
  `subscriber(&flag, P(args))`. The storage stays consumed: C11 has no atomic
  destroy, so the flag is never again an ordinary object in this model.
- `atomic_store_explicit(&flag, v, memory_order_release)` requires a value
  proven nonzero, `publisher(&flag, P)`, and a folded owned `P`. It consumes
  both and forgets the values in `P`'s footprint, because the acquiring thread
  may change them from then on.
- `atomic_load_explicit(&flag, memory_order_acquire)` returns an
  unconstrained `int`. With `subscriber(&flag, P)` held, the right is marked as
  read through that value until a C branch decides whether it is zero. The
  branch that knows it is zero keeps the subscriber right. The branch that
  knows it is nonzero exchanges the right for `P`. A load without the right
  returns a value and transfers nothing. A load while an earlier read through
  the same right is still untested is refused.
- Any other memory order is refused, including `memory_order_seq_cst`.

The rights are affine and unique per flag and side. They are not
thread-confined, so a worker contract may consume either right. Dropping a
right is allowed. Ordinary loads and stores of the flag need the consumed
storage ownership, so they are refused.
