# Stable views

This page is the durable design record for the meaning of `views` in the
kernel: a shared borrow whose covered memory stays unchanged and allocated
while the borrow is active. It records the laws, the representation, the
transitions, the call boundary, the limits, and where each rule is pinned by
a test. The public meaning for contract authors is in
[Resources](../concepts/resources.md); the kernel layout is in
[Kernel implementation](kernel.md) and [Separation logic](separation-logic.md).
The campaign that landed it, "fix-views", ran from 2026-09-11 to
2026-09-14; its dated checkpoints are preserved in the
[archived campaign record](https://github.com/clicklang/click/blob/0e1f41f01614184635ccabcd3766cbb3a6120dea/issues/fix-views.md).

## Meaning

A **view** is the read-only resource a proof can hold. A **borrow** keeps
its backing resource stable for a **borrow scope**. In a return clause,
`from` names the **borrow source**, the input clause that supplies the
backing. A **reborrow** takes its authority from an existing borrow.

`owns memory(R)` is exclusive usable authority over the selected range; a
direct read needs no separate view. `views memory(R)` is shared, read-only
authority for a borrow scope: the covered contents and the allocation
lifetime stay stable until the scope ends. Two views of overlapping memory
may coexist; readers never prove disjointness. Usable ownership and an
active independent view of overlapping memory cannot coexist: the lender
keeps a recovery entitlement, not usable write authority. Ownership and a
view of disjoint ranges coexist, and writes to the owned part preserve the
viewed part. A view of a structural resource preserves its selected
structure, its memory dependencies, and its advertised facts for the scope.

Even a same-value store conflicts with a view: stability excludes
conflicting access rather than checking equality afterwards. Initialization
writes, bytewise stores, deallocation, lifetime end, and opaque call effects
obey the same rule. A view freezes the range selected at borrow entry and
never retargets when a pointer-valued field changes; a view of a pointer
cell does not protect the pointee unless the resource body includes it. An
empty range grants no dereference, protects nothing, and proves neither
nonnullness nor a live allocation. A call requirement whose range endpoints
are equal under the checked context needs no backing or borrow transition,
matching the resource algebra's empty-range entailment. With 64-bit endpoints
the context must also show that the end lies within an object, because the
callee may use that bound and no backing supplies it. Unknown endpoints
continue through ordinary backing checks.

## Laws

Every transition below preserves these laws with an arbitrary compatible
frame present.

1. Authority conservation: a byte range's write authority is usable in one
   component, suspended in a borrow, or transferred. Suspending it leaves no
   usable copy in a folded owner, an implicit stack capability, a callback
   frame, or a remembered composition.
2. Reader stability: while a view has valid access authority, no compatible
   component can write or invalidate its bytes.
3. No view-to-owner entailment: recovering ownership is a transition with
   closure evidence and the unique recovery entitlement, never an
   entailment, a normalization, a fold, or a theorem.
4. Descriptor/authority separation: copying, dropping, or deduplicating a
   description changes no live share and no recovery entitlement.
5. Exact identity: scope, borrow, allocation lifetime, resource occurrence, and
   support generation are semantic identities; equal written forms and equal
   values do not identify them.
6. Supported facts retain support: an owner-supported observation is usable
   only through its current support; a borrow-supported one also needs the
   active borrow; a fact about an old state is history, not authority.
7. Locality: rule checking touches the named authority and its indexed
   dependencies, never the whole frame.
8. No authority from unknown aliasing: a lending partition needs checked
   separation or shared backing; failure to prove overlap is not
   disjointness, and two read requirements may alias.
9. Branch conservation: alternative paths each reason from the entry
   resources; a join never adds their capabilities together.
10. Checked orchestration: tactics, lowering, and search propose
    transitions; the kernel checks each against the actual predecessor and
    its evidence.

## State

The borrow ledger (`src/kernel/borrows.rs`) lives in the checked state root
beside the resource context and is shared by ordinary evaluation, modular
calls, proof execution, and certification. It is persistent, indexed, and
opaque: every transition produces evidence bound to the exact predecessor
state identity, and identity changes only on authority-changing transitions.

| Record | Holds |
| --- | --- |
| Scope | Fresh identity, active flag, root share, close entitlement, parent scope and pinned parent share, dependent child scopes, holds. |
| Borrow | Scope, supporting occurrence, escrow (the suspended owned pieces), permitted descriptions, origin (escrowed, reborrowed, or borrowed contract input), memory backing. |
| Share | A node of a binary split/join tree for one scope: holder, parent, children, pinning child scope. |
| Binding | Per resource occurrence in the resource context: borrow, scope, share, support, the viewed description, and an optional hold. |
| Indexes | Concrete active memory intervals (dyadic), symbolic protected ranges per block, and the count of borrows that protect memory. |

Descriptions are copyable; shares are conserved; the close entitlement is
unique; recovery happens once per escrow. Only the reconstructed root share
can end a scope. A binding is what carries authority into a resource
occurrence; the resource context's dependency root is the canonical copy
and the state mirrors it.

A **hold** keeps a borrow scope open. A **share** tracks a participant's
authority in that scope. **Escrow** is ownership reserved for restoration.
Use *release a view* for giving up the selected resource, *end a borrow*
for closing its scope, and *restore ownership* for returning the escrow.

## Transitions

| Operation | Evidence | Result |
| --- | --- | --- |
| Lend | Usable ownership, a fresh scope | Escrowed owner, recovery entitlement, a description and the root share for the borrower |
| Lend composite | An owned head with its checked one-level frontier | The head escrowed, primitive pieces indexed for protection, nested composite and viewed pieces admitted as descriptions without byte backing |
| Borrowed contract input | A contract `views` clause at function entry | A root with no close right: the lender lives outside the modular proof |
| Reborrow | A live parent binding | A child scope pinning the parent share; the child carries only the description that authorized it and the backing under it |
| Split, join, transfer | Exact siblings and holders | Conserved shares |
| Project | The kernel's one-level expansion of a permitted composite view | A derived description on the same borrow, identity unchanged |
| Hold, release | A live binding | A restriction on the scope that End refuses while it exists; each change mints a fresh ledger identity |
| End | Close entitlement, full root share, no dependents, no holds | The scope ended, the parent share unpinned |
| Recover | An ended scope and the unique entitlement | The escrow restored exactly once |

Projections keep the ledger identity because each description is
re-derivable from its parent by a checked expansion. Holds and releases mint
fresh identities because they change whether a scope may end, which joins and
evidence checks must distinguish. The composite's binding also carries the
hold, and every join and recovery compares bindings.

## The call boundary

For reborrowed views, the planner checks each requested range against its exact
parent binding before grouping it. The child opening preserves that permitted
view, so its descriptions carry the already-checked restrictions directly;
group construction and description creation do not repeat range entailment.
Live binding, participant, scope, and recovery checks still use the ledger.

Calls are planned jointly and body-independently. Exclusive (`owns` and
`consumes`) requirements are reserved first, from a direct owned entry, from
a held owned composite opened one level, or definitionally when the
requirement's expansion is empty. A folded owner's published view does not
back a memory view unless the owner holds a borrow: the owner is opened one
level, unless the call takes it whole
(`mdtests/a_call_reads_part_of_a_resource_held_since_entry.md`,
`mdtests/a_call_does_not_read_part_of_a_resource_it_takes.md`). Views are then
backed: from an owner by lending the requested subrange and keeping the remainder usable, from the
caller's own view by a reborrow, from an owned composite by a composite
lend, and from a different owned composite or the caller's owned frontier
when the viewed composite's checked expansion is covered piecewise and its
facts hold at the call. Nobody holds the viewed composite then, so every piece
its body writes is spent on its own, also where two name the same bytes: the
callee may take the pieces as separate
(`mdtests/one_cell_does_not_back_a_view_of_a_pair.md`,
`mdtests/one_folded_cell_does_not_back_a_view_of_a_pair.md`). Pieces in locals
or in a string literal need no owner, but have to be separate in the same way
(`mdtests/one_local_does_not_back_a_view_of_a_pair.md`,
`mdtests/one_string_literal_does_not_back_a_view_of_a_pair.md`). A quantified fact the caller states matches the
body's fact up to its binder and the registered loads that binder indexes.

During one transfer, `CallFootprints` in
`src/kernel/functions/call_footprints.rs` shares the ranges of a unit
composite or view whose unguarded memory clauses depend only on arguments.
The key is the exact composite with its arguments under the transfer's fixed
definitions and equalities. Coverage spends each written nonempty piece.
Emptiness and partition expansion use the normalized children for the
requested access mode. The caller still supplies each occurrence, the ledger
still checks its dependencies, and the callee's partition is composed jointly.
A body reading memory requires expansion in the relevant state. An
unconditional fixed positive cell can answer the emptiness question alone.

Symbolic body facts are checked in the form lowered at the call.
When a check misses a fact stated under another pointer spelling, prove
the required form with `have` and `rewrite` before the call.
A refused assembly retains the first missing body fact's written clause and
its call argument bindings. The diagnostic names that clause even when its
current-state lowering is just `false`; formal names that differ from their
call arguments are accompanied by the bindings. Hand-built definitions without
source metadata retain the lowered-judgment diagnostic. The original C call
and stale-field reproduction is checked in
`mdtests/composite_view_assembly_names_broken_body_fact.md`.

Coverage starts from the exact owner occurrence checked before reservations.
A call does not join owned fragments. To lend a complete object held as
separate fields, explicitly fold a resource owning the whole object and unfold
it before the call. Constant-range composition consumes indexed pieces and
stops at the first gap. Neither a gap nor a complete tiling is classified by
searching or normalizing candidate fragments during call preparation
(`mdtests/a_kept_view_of_mixed_width_owned_fields_is_lent_until_released.md`,
`mdtests/a_kept_view_of_owned_fields_with_a_gap_is_refused.md`,
`mdtests/writing_a_field_while_its_kept_view_is_lent_is_refused.md`).
If memory splitting assigns a fresh occurrence
to a residual fragment, the planner accepts it only when the original owner
uniquely supported the view and the residual is contained in that owner. It
refuses any other equal-looking replacement. Declared automatic scalars have
explicit byte ownership and follow this ordinary owned-occurrence route. A view
of their allocation remains an execution permission. Owners of scalars whose
addresses the program never takes are omitted from observable separation
compositions: structural separation already protects them, and unrelated local
declarations must not restate the pointer frame. Addressable locals remain in
those compositions. A view
of other live caller-local storage with indexed evidence of no explicit memory
resource is backed by a checked local-storage borrow. Classification checks the
allocation's memory-fact bucket, not whether fragments jointly cover the view.
Any partial owner or view selects the explicit route. Nonconcrete memory
allocation identities, or pointer-alias facts alongside memory resources,
conservatively require explicit backing rather than an alias search. A retained
count of nonconcrete memory facts updates with each persistent resource edit;
classification does not scan that frame. Its byte
range must fit inside the live allocation. Checked entry storage includes
fresh by-value aggregate parameter copies as well as the caller's original
locals. The borrow grants a callee share and a caller close right, but escrows
no owned fact; closing it restores implicit access without adding an ownership
resource. Opening a root checks the retained allocation and byte range
against indexed live borrows. Ambiguous coordinates require a separation
proof at call entry. Worker reborrows use the selected existing binding.
Permanent constant storage, a constant of static storage or a string literal,
retains intrinsic read authority and is neither lent nor recovered. A `const`
local is lent like any other local, since its storage ends with its scope. No
call may write read-only storage of either kind, whether its footprint names
the storage or only an address known to equal it. No owner bounds such a view, so the call checks it against
the block's storage (`block_storage_covers` in `src/kernel/borrows.rs`), as it does a
local's. A pointer that only equals one into permanent constant storage takes
the authority of the view the caller holds there, whose range bounds it.

A function has read-only views of its own string literals and those of
functions it calls directly. A composite such as `cstr_at` can use this
authority when its checked one-level expansion consists of literal bytes
and its body facts follow from those bytes or the caller's established facts
(`string_literal_composite_view` in `src/kernel/functions.rs`).
An argument can name the literal directly or through a unique stated
alias. `EqualityGraph::unique_string_literal_alias` looks up the written
address in the literal-alias index. Two distinct literal aliases leave
the choice ambiguous. Check the facts with the pointer and length as passed
first. Only a miss needs a second check at a distinct literal address. If
both fail, the diagnostic uses the original arguments.
For a single pointer parameter, a piece based exactly at that argument can
use the selected literal for coverage. Re-evaluate displaced pieces at the
resolved arguments. An equality at a one-past pointer cannot lend a byte
from an adjacent literal
(`mdtests/a_displaced_view_cannot_borrow_an_adjacent_literal.md`).

When the terminator and prefix clauses determine a length, the planner
can read it from the first matching byte at or after the pointer's offset
(`CallValuePlan::infer` in `src/kernel/search/call_values.rs`). Expansion
writes the length in the call map. The ordinary transfer checks the entire
view at that value. Without a unique choice the caller can supply a value.
The planner and checker recognize the same typed clauses in
`src/kernel/literal_bytes.rs`. With a concrete literal and length, checking
uses the slice starting at the pointer's byte offset. It checks the marker
at the supplied index, charges one unit for each prefix byte inspected, and
checks initialization through the marker by bounding the interval, including
the machine addition for its end. The checker never looks for a different
length. Other clauses still need their ordinary proofs. Byte checks confer
no authority to read storage and do not establish separation.

A view of a composite whose checked one-level expansion is only
unsupplied caller-local storage, such as `cstr_at` of a local `char` array, is
backed by those pieces: each is lent as a checked local-storage borrow, as a
plain view of it would be, and the composite needs no owner
(`local_storage_composite_pieces`). Its body facts must hold at the call; a
`defined(...)` read at a constant offset holds when the state stores a
value of that width there. A missing fact is refused by name, as an assembly
from owned pieces is
(`mdtests/a_local_char_array_lends_its_c_string_view.md`,
`mdtests/a_local_char_array_view_names_the_fact_its_bytes_lack.md`). A
contract that owns memory which a resource among its inputs views, at any
depth, is refused at entry, as one that also states the `views` itself is: the
held resource keeps that memory unchanged, so no caller can supply both
(`admit_declared_entry_resources`,
`mdtests/a_contract_may_not_own_a_cell_its_resource_views.md`). Cross-clause conflicts (an owned clause overlapping a
viewed one, or an owned piece inside a viewed frontier) are refused at
planning as proven overlaps. A lent composite the caller holds is apart from
the caller's other owners by the partition, found by one lookup of its
occurrence in `ExecutionState::held_partition`, and needs no boundary check
(`mdtests/a_call_may_view_a_resource_beside_an_unrelated_owner.md`). This takes
a definition that owns every cell its footprint is read from
(`footprint_reads_only_owned_cells`), so that the body is still the one the
partition admitted, and a head no `with` holds open, which would be listed
beside its own body. For any other composite lend, the planner checks the
selected body frontier against the original entry partition, which still
indexes the owners removed by reservation. The check visits the explicit
frontier and uses indexed boundary queries. An undecided boundary retains
its ordinary separation obligation
(`mdtests/an_ownership_boundary_refusal_spells_a_goal_that_pastes_back.md`,
`mdtests/an_open_resource_is_not_lent_apart_from_its_own_body.md`). Where owned clauses split a
symbolic owner, each remaining piece is lent whole for the views it covers, so
a view that may reach into the owned part has no piece to come from
(`mdtests/a_call_owns_and_views_parts_of_one_symbolic_buffer.md`). A view
adapter that materializes a head from the caller's own pieces carries the
partition established by consuming those pieces into the borrow.

A declared mutable effect is a consequence of the transferred authority.
Each effect range is compared with the full checked view frontier; an effect
and a view reserved from distinct caller occurrences are disjoint by the
partition invariant, while the same occurrence needs an arithmetic proof.
An ordinary verified call with exact write ranges requires those ranges to
be separate from the caller's pre-existing live borrows. The proof uses the
ranges selected at call entry. A range the caller's facts prove empty writes no byte, so it owes neither this
separation nor one from the caller's owners.
The call projection retains exact owned ranges from finite folded bodies,
including nested ordinary owners and named children with known fields.
A matched body contributes exact ranges when the projection selects its
constructor. Undecided guards, unresolved arms, and unnamed memory keep a
conservative footprint. The projection retains decisions for body guards
and explicitly guarded write segments. A false guard contributes no range.
Call retirement requires the full input allocation to be separate from the
entry ledger, including borrows opened by the call. This applies to a definite
free and to an output that leaves the allocation's continuity undecided.
Scope exits, function returns and throws, and temporary cleanup check the
ledger by automatic object identity. A live borrow pins its backing object until the borrow ends,
including when its protected bytes have symbolic bounds. Retained proof
events repeat the same check.

A loop head with a checked write set requires separation from the
active borrow footprint. An explicit proof can state this fact with `have`
before `loop`. A memory-writing loop with active borrows needs a usable write
bound. When several exits join, any memory cell the successor drops or
abstracts also needs separation from the shared exit borrow footprint. Its
proof belongs at loop entry, where it cannot depend on the joined state's
fresh values or exit equations. A branch join owes no separation: each
arm's writes were checked against the borrow footprint when they ran, so the
arms cannot disagree about a protected byte, and the join keeps the cells the
borrow protects and forgets the others
([`a_branch_join_under_a_view_owes_no_separation.md`](https://github.com/clicklang/click/blob/master/mdtests/a_branch_join_under_a_view_owes_no_separation.md)).
A join with active memory borrows still requires the arms to agree on
allocation and block state (`SymbolicMemory::declares_same_storage_as`). The
markers that calls, loops and inner joins leave in the block map, and the heap's
records of which bytes were written, are not storage: the arms may differ in
them, and the join merges them
([`a_branch_join_under_a_view_accepts_a_call_on_one_arm.md`](https://github.com/clicklang/click/blob/master/mdtests/a_branch_join_under_a_view_accepts_a_call_on_one_arm.md)).

Population member exchanges and opening or closing a private body or an
authority wrapper check each owned memory range in the selected body against
the live borrow footprint. State the separation before the rewrite with
`have separate(...)`. The rewrite checks the same premise when validating
the ownership exchange.

Direct scalar assignments to address-taken locals and stores through their
addresses require separation from the ledger's live memory footprint,
including same-value writes. A nested reader reborrows the local borrow through
its exact resource binding.

Direct modeled pthread operations and verified calls with mutex effects
require the mutex representation bytes to be separate from the live borrow
footprint. The obligation uses the evaluated mutex pointer at entry and the
modeled representation size, so the caller can name a field's byte range
even when the protocol identifies the storage by another spelling. Modular
construction checks the destination fields, or the complete result span for
a construction return. Fresh aggregate result temporaries cannot have a
prior borrow. Automatic initialization checks the active-borrow index for the
storage identity.

For a suspended modeled-pthread worker borrowing a parent view, the checked
entry splits the parent's current share. The parent retains one sibling and
the worker reborrows the other. A join ends that worker's child scope, returns
its share, and joins only available siblings on that share's ancestry path.
The parent binding advances when its retained share is recombined, so any
other live child stays pinned and the original root returns only after every
share is back. For implicit local storage, the first worker opens one checked
local root held by the parent. Later workers split its retained share rather
than opening another root. The thread ledger indexes the parent's local share
by the exact viewed fact, without adding a resource fact to the parent. Each
join returns its own share; the final join closes the root and restores
implicit access. The thread ledger also retains the checked sequence's origin
and current borrow roots across function return for contract certification.
For an explicitly owned memory piece, the first worker escrows that piece in
a parent-held root. Its checked view remains in the parent resource context;
later workers split that view's retained share. The final join removes that
exact bound view occurrence before recovering the owner. Ordinary resource
consumption cannot remove a view description, so this removal requires the
borrow binding and occurrence identity checked at recovery.

At return, obligations are validated before recovery: the callee's shares
are transferred back, call-created scopes end, escrows are recovered, and the
evidence (entry transitions, releases, recovery transitions, the recovered
ledger) is rechecked from the callee root. A returned view is accepted only
as a lent input, through a preserved outer binding, as a projection of a
returned owner, or as permanent constant storage. Every produced composite's one-level
frontier is checked against what the caller holds across the call, escrowed
owners included, so a produced body cannot duplicate authority. These view
checks inspect the declared output delta recorded by contract evaluation, not
the unchanged caller frame. Supported projections retain their exact owner
occurrences. Recovery restores each escrow with incremental insertion, without
whole-block normalization or old-old ownership checks; explicit composition
handles any joins a later proof needs.

### Escaping borrows

A composite whose body packages a borrow-backed view carries a hold on the
borrow's scope. Folding moves the hold onto the head. Unfolding passes it to
its viewed children. Refolding all remaining pieces reuses their hold.
Refolding selected pieces while siblings remain gives the new head its own
hold on the same borrow. The siblings keep their original hold, so consuming
the new head leaves their backing protected.

`produces cursor(...) from input` names a checked `views` or `consumes`
requirement. Its normalized requirement index travels with each emitted child
occurrence. An `owns` return carries its reserved input occurrence directly.
The caller checks the emitted pieces against the selected borrow and attaches
one hold per returned head. A returned head that owns a resource with a
`views` of its own is refused: its frontier does not show that borrow, so the
caller would release the hold while the head still views the memory.
`CompositeResourceDefinition::nests_a_view` records this once per definition.
A head with a `views` of its own (`has_a_view`) whose guard is undecided at the
call is refused for the same reason: its body stays folded and shows no view. Consuming a composite releases its hold unless
the call transfers it to a returned head. Recovery restores the owner after
the last hold for its borrow ends.

An assumed `projects S(...) from input;` uses a named view of a token.
The interface supplies the one fact hidden by abstraction, coverage of
these read-only children by this input. `ResourceViewSource::Projection`
retains its normalized requirement index through substitution and
interface comparison. The call selects that stable view by index and
uses the same escaping hold and recovery as for a covered return.
If an already held composite publishes the selected token, the call
borrows that composite. Recovery retains its original hold and gives
the new head a separate hold on the same borrow. Either head can then
be consumed while the other keeps the backing live.
A missing view, a transferred hold in its place, an owned child or an
undecided frontier cannot supply this operation. Body certification
refuses the extra assumption.

A [Rust getter](../reference/rust.md#publishing-a-returned-loan) can
forward the projection it obtained from a call. Its contract names the
input view and projects the returned resource from that view. The
importer binds the owner by parameter position before it lowers any
caller. A local getter can also infer the projection by following
the MIR return place through copies and reborrows. In both cases,
`ResourceViewSource::ForwardedProjection` requires a produced composite
with a live hold at exit. The held view must equal the selected input,
and the borrow and support occurrence must match the entry binding.
The checker looks up the unique output and the indexed input directly.
It cannot use an equal-looking view on another borrow. The caller
receives a hold on its own selected backing until the returned loan
ends. No new opaque coverage promise is available to the getter.

A helper can reborrow a projected cell. Its support index selects the
held composite that published the cell. Expand that head once and lend
the whole head in a single escrow, including any checked child views the
helper requests. The caller recovers that same head with its hold and
the observations it published on entry. The reverse support index
selects those observations by occurrence. Each keeps its identity and
memory dependencies. A local assignment may already have invalidated
an observation of the payload. The checked expansion can still lend
that payload, but recovery only restores observations present at entry.

When observing a held head, select its published children by the same
reverse index. A child can name the input view itself. If the caller
already holds that view, the return omits a duplicate. In this case
the active binding identifies the original input occurrence. An equal
view from an unrelated occurrence cannot supply a missing child.

## Footprints and storage

Footprints are bytes. Coverage, subtraction, overlap, and entailment of
memory resources are decided bytewise across element widths. Entry checks
the selected owned and viewed inputs before using their partition as
separation evidence. A write beside a live view requires separation from the
retained backing footprint. The statement checker can use the exact fact, its
symmetric form, or a stated separation indexed by the exact fixed-width byte
spans. Proofs of symbolic containment and separation use ordinary proof
tactics. The old alias-enumerating write guard is used only in tests.

A nonempty subrange borrow prevents freeing or reallocating its allocation.
Plain `free` with live memory borrows requires separation of the allocation's
complete byte range from the retained active-borrow footprint. The proof
prerequisite uses the argument at the free's entry point. `free(NULL)`
leaves the state alone.

A pending `realloc` retains the borrow footprint at the call. A successful
result requires separation from the full old allocation before retiring it.
A failed result leaves its old allocation and borrow ledger intact.

A `static const` block is read-only storage with permanent read support and
cannot give mutable memory an unbounded borrow. Loop-head and interface havocs
keep a cell only when a borrow protects it and drop zero-width cells.

## Facts, observations, and composites

An owner may read directly and observe its composite without lending to
itself: the observation is a projection recorded against the owner's
occurrence and disappears with it. A borrowed composite's observations keep
the borrow identity through projection, fold, unfold, `with`, `close`,
normalization, range splitting, and callback-fact extraction. Three outcomes
stay distinct: a copied value or a state proposition may remain true
after a borrow ends; a claim about the current cell needs checked framing;
permission to load needs current authority.

A composite body's facts may be covered by a stable view when they depend
only on memory the borrow stabilizes; a fact that counts a population or
claims allocation liveness is not borrow-stable and such a composite cannot be
lent. A `fold`, or the close of a `with`, stores a view only when something
keeps the viewed memory unchanged: a tracked borrow on the view (a `views`
input of the function has one), an owned resource this path opened that
already held the view (`OpenedResourceViews`), or memory that nothing can
write or end: a constant of static storage or a string literal, but not a
`const` local, whose storage ends with its scope. A view of a range proved
empty names no memory and may always be stored. Any other view is only an
observation of an owner somewhere in the function. That owner could still
write or free the memory, so the stored facts would outlive the values they
describe. This holds however deep the owner is folded, whether a loop keeps
it from the body, and whether or not the resource body states a fact of its
own (`mdtests/fold_cannot_view_memory_its_context_owns.md`,
`mdtests/a_folded_view_of_a_resource_its_context_owns_is_refused.md`). To
store the memory, write `owns` for it in the resource body, or lend it to a
function that takes it as a `views` input and folds there. An owner can still
lend a resource it folds to a function that only views it, if the body owns
the memory. For `resource tb(t: int32*)`, a body of `views *t;` is refused when
a function that owns `*t` folds it. With this body the fold is accepted, and
the callee's `views tb(t);` stays as it was:

<!-- verified-example: mdtests/an_owner_lends_its_memory_through_a_resource_that_owns_it.md -->
```click
resource tb(t: int32*) {
    owns *t;
}
```

A valid context is a partition: distinct owned occurrences are bytewise
disjoint, composites included, and the kernel does not reason inside a
folded composite beyond its one-level frontier. Frame queries that keep a
loaded cell's name across a call or loop havoc read indexed separation facts
and exposed owned-memory members. They do not open recorded composites
automatically; expose the selected ownership with explicit observation or
unfolding when the existing facts do not establish the frame. The separate
store path may open selected live instances through its cached-cell argument
index. The viewed pieces of an observed population family, or of more than
one unit, are observations rather than escaping borrows. A produced
resource whose body has a `views` must be one unit of a family no population
count observes, because `from` names one borrow for one returned resource.

## Loops and branches

An outer view stays active through loops; per-call borrows close before the
backedge, and the loop's borrow identity, participant, and bindings must match
at the head. A join requires identical ledger identity, participant, and
bindings across arms, so a borrow ended on one arm cannot join into
unconditional ownership. Proof rebases require identical borrow authority.

A loop that declares resources gives its body plain views of what the function
keeps. No borrow holds those views, and the function owns the memory again
after the loop. Inside such a loop `fold`, and the close of a `with`, refuse to
store a view that nothing keeps stable, as they do everywhere
(`mdtests/a_loop_body_may_not_store_a_view_of_memory_the_function_owns.md`).
A view of a function input carries its borrow into the loop and can be stored
(`mdtests/a_loop_body_may_store_a_view_of_an_input.md`). So can a view that came
out of an owned resource the body opened
(`mdtests/a_scope_in_a_loop_may_keep_the_view_it_opened.md`).

## Certificates, diagnostics, and complexity

Borrow transitions are part of the proof object; expansion, profile, and
audit run under the same rules and agree with verification. Refusals carry
a category, the operation, a bounded subject, identifiers, and the origin;
proven overlap is distinguished from unproved separation.

Shares, borrows, and support are indexed by identity; memory by allocation
and range; dependencies by their immediate parent. Persistent edits are
logarithmic. The known violation of the
[efficiency contract](verification-efficiency.md) is the borrow-preserving
havoc, whose cost is cells times symbolic borrows in one block; it is pinned
as a measurement.

## Suspended worker recovery (internal checkpoint)

`src/kernel/threads.rs` uses the same checked partition and verified-call
summary as synchronous calls, but keeps the worker's output resources and
postconditions in an opaque completion registry. Spawn requires termination
evidence for the exact verified function unless the direct worker and its
spawner both declare `diverges`. The termination graph treats the linked
suspension's worker as a direct dependency. Any other use of its address
still contributes to the callback check. Failed creation preserves the
parent. An empty or ambiguous summary is refused.
Creation requires entry separation for each exact worker write range against
existing borrows. A whole-allocation retirement also covers borrows opened by the
worker transfer. Both conditions are checked at `pthread_create`, before
either runtime outcome can be used. Successful creation exposes the write
and retirement effects to the parent. An unresolved write projection keeps
its conservative admission check.

Join composes the explicit worker output delta into the current parent frame
and closes just that worker's borrows against the current ledger. It never
restores the saved parent ledger or memory. This permits two disjoint workers
to join in either order while the other worker's job view stays protected.
A registry entry is consumed once; a foreign handle or a user resource token
cannot authorize recovery. A valid join succeeds on return. A completion
for a worker declared `diverges` can block and a collecting helper must
allow divergence too.

A `shares` input keeps a folded resource as opaque support. The suspended
call splits its borrowed permission, restores the original support to the
parent and removes the implicit returned instance from the child's output
delta. The parent binding follows the retained leaf at each split and its
ancestor on each reunion. Each join returns only the worker's share. No
participant gains a close right or a stable observation. The scaling test
`shared_worker_scales_with_the_selected_loan` checks the cost of starting
and collecting siblings against the same loan.

The modeled pthread C binding uses this checkpoint. Resource definitions carry
a thread-confinement property computed when they are built. An authority
control, whose body owns a population authority, is confined: moving the
control alone would not transfer the authority's borrows or mutex custody. A
resource containing a confined resource inherits that property. Bodyless
members and ordinary exclusive resources are not confined by their
definitions; a worker handoff still needs a checked resource partition and
stable borrow plan.

The binding admits exclusive transfer of external memory and stable views,
including views backed by live local storage without an ownership annotation.
The local borrow remains active from spawn to join, so the parent cannot write
its viewed bytes or end the allocation lifetime early. Exclusive transfers of
caller stack/global/static storage are refused until ordinary accesses to that
storage enforce thread authority; dropping an ownership fact alone would not
block the caller's implicit storage access. Nonconfined composite, token, and
named-instance resources may cross the worker boundary when the checked plan
supports their transfer. A reborrow pins its parent share, and
checked splitting lets multiple overlapping readers recover independently.
Pthread imports and the modeled create/join calls are separate from native
pthread runtime validation. Heap protocols and composite or escaping borrows
remain outside this checkpoint.

## Synchronous borrowed ownership

Ordinary synchronous calls with borrowed owned-memory requirements also carry
an exclusive call receipt in the production ledger. The existing resource
planner reserves each footprint and leaves disjoint caller authority usable;
the receipt records fresh call identity, participants and selected ownership
supports. Nested borrowed-memory calls pin their containing exclusive call
until checked return. Return consumes the exact receipt once, and evidence
must show the closed receipt in the terminal successor before canonical
caller-root restoration. A receipt grants no additional memory or allocation
authority; reads/writes and updated contents use the existing resource and
checked call-result rules. Move/consume and suspended worker protocols are
separate. See the [Rust production assessment](https://github.com/clicklang/click/blob/master/design/rust-borrow-authority-assessment.md)
for tests and the remaining local-reference lifetime boundary.

## Model-only extensions

`src/kernel/tests/borrow_model_tests.rs` is an executable model with a
bounded search that checks, beside the production rules, two-context
partition and transfer, shared readers across contexts, shared and exclusive
reborrows, a returned field borrow, a mutex handle with an invariant-owned
payload and one guard, and a thread-local cell confined to its context.
These are checks of the abstraction boundaries for later threading and Rust
work, not verified mutex or atomic C operations: scheduling, atomics, Rust's
alias rules, and exclusive local-reference reborrows remain outside this checkpoint.

The [Rust resource correspondence](https://github.com/clicklang/click/blob/master/design/rust-resource-correspondence.md)
pairs the `rust_correspondence_` model traces with Rust compiler/runtime
witnesses for moves, shared field borrows, exclusive reborrowing, and disjoint
fields. It records the conservative field model's limits and the distinction
between compiler-checked borrow legality and Click's functional claims.

## Regression map

| Rule | Tests |
| --- | --- |
| Lend, read, close, recover, write; same-value store refused | `checked_two_reader_lifecycle_recovers_exact_escrow_once`, `owner_authorized_write_into_a_lent_range_is_refused`, `owner_authorized_same_value_store_into_a_lent_range_is_refused`, `owner_authorized_aggregate_copy_into_a_lent_range_requires_separation` |
| Shares and scopes | `splitting_and_joining_require_exact_linear_siblings`, `shared_reader_recovery_rejects_wrong_sibling_reuse_and_stale_branch`, `nested_reborrow_must_rejoin_each_parent_before_scope_end`, `an_old_descriptor_is_refused_after_a_fresh_scope_over_the_same_resource`, `checked_call_evidence_rejects_stale_or_swapped_recovery` |
| Aliased views and nested readers | `candidate_joint_planner_reuses_one_escrow_for_two_aliases`, `candidate_rejects_new_output_view`, `mdtests/stable_view_nested_reader.md` |
| Partial borrows and widths | `mdtests/stable_view_partial_borrow.md`, `bytewise_overlap_is_decided_across_mismatched_element_widths`, `memory_entailment_relates_two_spellings_of_one_byte_footprint` |
| Free and realloc under a borrow | `heap_free_requires_separation_from_an_interior_borrow_until_it_ends`, `realloc_failure_preserves_a_borrow_and_success_requires_call_entry_separation`, `call_retirement_requires_separation_from_its_own_borrow` |
| Local borrows, bounds, and lifetime | `candidate_local_array_view_uses_a_checked_borrow_and_recovers`, `thread_local_view_blocks_writes_and_all_scope_exits_until_join`, `automatic_lifetime_event_rejects_active_local_borrow_and_forged_retirement`, `local_views_preserve_aliases_check_bounds_and_mint_no_owned_escrow`, `mdtests/stable_view_local_job.md`, `local_job_views_expand_and_reverify_without_ownership_annotations` |
| Locals and empty views | `active_stable_borrow_requires_separation_for_local_assignment_and_alias_store`, `mdtests/direct_local_write_separation.md`, `candidate_local_array_view_out_of_bounds_is_refused`, `mdtests/empty_view_authorizes_nothing.md` |
| Entry footprint | `field_derived_view_does_not_retarget_after_a_pointer_write` |
| Composites | `composite_borrow_protects_primitive_frontier_and_restores_head_once`, `projection_extends_permitted_descriptions_without_a_transition`, `candidate_composite_with_unstable_facts_is_refused`, `candidate_composite_view_is_backed_by_a_covering_owned_composite`, `mdtests/produced_composite_body_overlapping_a_held_owner.md` |
| Explicit frame evidence | `frame_queries_ignore_folded_compositions_until_explicitly_opened`, `mdtests/call_keeps_an_uncached_flat_field_beside_folded_state.md` |
| Open and close | `mdtests/rb_augment_callbacks_helper_mutates_body_stepwise.md` (a viewed open closes the same way from a step as from `step_until(function.exit)`), `execution_open_scope_owns_entry_body_and_close_transactionally` |
| Escaping borrows | `a_hold_blocks_ending_the_scope_and_changes_identity`, `escaping_borrow_keeps_the_borrow_open_until_the_composite_is_consumed`, `consuming_the_composite_recovers_the_owner`, `mdtests/borrowing_composite_survives_an_owning_call.md`, `examples/input-cursor` |
| Effects | `candidate_rejects_mutable_effect_overlapping_a_composite_view_piece`, `candidate_allows_a_mutable_effect_reserved_from_another_owned_occurrence` |
| Callbacks and refinement | `stable_view_refinement_uses_checked_variance_for_subranges`, `mdtests/rb_augment_callbacks_helper_owns_without_separate.md` |
| Loops and branches | `loop_havoc_requires_a_checked_set_disjoint_from_active_borrows`, `loop_back_edge_refuses_a_dropped_share_or_a_regenerated_root`, `abstract_join_rejects_a_borrow_ended_on_only_one_arm` |
| Suspended workers | `src/kernel/tests/thread_transition_tests.rs` (both join orders, linear completion rights, refusal paths, scoped termination, withheld guarantees, backing lifetime, and four-size recovery scaling) |
| Evidence | `hostile_transition_payload_is_rechecked`, `transitions_are_bound_to_their_exact_predecessor`, `session_rejects_a_stale_identity_before_reverification` |
| Scaling | `local_view_work_tracks_the_explicit_delta_not_ambient_local_storage`, `lending_the_rest_of_a_symbolic_owner_follows_its_views`, the four-size curves in `src/scaling_tests/kernel/borrows/`, `interface_binding_inheritance_visits_only_claimed_bindings`, `loop_head_havoc_work_over_cells_and_symbolic_borrows` |
| Model | the `r27_`, `r28_`, `r29_`, and `r30_` tests in `borrow_model_tests.rs` |
