# Forgetting memory the caller does not hold

Status: proposed. This branch implements part of the rule, for locks, thread
operations and typed mutex use. The rule at every call was only prototyped,
and the prototype is not on this branch.

## The hole

After a caller gives memory away, another function may change it. Click today
keeps every fact about memory outside the callee's declared footprint, so a
stale fact survives:

```c
void take(int *o); int *get(void); void put(int *p);
void f2(void) { int *p = get(); *p = 9; put(p); }
void f(int *o) { take(o); f2(); }
```

`take` consumes `o` and ensures `*o == 7`. `get` may return the same block, so
`f2` may write it. `f2` has an empty contract, and `f` still proves
`*o == 7`. No thread is involved.

**Proposed rule:** a call forgets every fact about memory the caller neither
owns nor views, whether or not the callee declares a write. The alternative,
refusing `f2` until its contract names the write, asks a pool user to name a
block they cannot name.

## What was measured

On 2026-12-23, scratch prototypes on this branch merged with the draft for
produced memory (`a1e7b195`):

| Prototype | Run | Breaks because of the rule |
| --- | --- | --- |
| First sound version | 106 candidate mdtests | 46 |
| One forgetting step, change 3 below | all 3,932 passing mdtests | 22 |
| Same | 296 examples | 28 |
| All three changes below | the same 106 candidates | 18 |
| Same | those 28 examples | 25 |

The last prototype had no full run, so 18 and 25 are not totals. 165 more
mdtests, mostly C++ and imports, could not be run by the script used and are
untested. 19 more examples could not be judged: 18 also failed with the rule
off, and one timed out. Every false program tried was refused. There were no
unit tests, scaling tests or timings.

The 18 mdtests, sorted by reading their contracts:

- **A global nobody holds: 2.** A `views` line repairs each.
- **An array the contract only calls `viewable`: 2.** `views a[0..n];` in place
  of `requires viewable(a[0..n]);` repairs each.
- **Only `viewable(p[0..1])` is promised: 1.** `views` does not repair it. The
  cause is unknown.
- **The caller holds the memory and Click does not see it: 13.** None of these
  should need a contract change.

Most of the 25 examples were not traced. Many are Rust boxes and slices.

## What the rule needs first

Recognizing held memory across a call has three gaps:

1. **Several pieces at one pointer.** `kept_memory_range_holding_access` accepts
   a kept range only when it is the sole range at its base. Lending
   `p[mid..len]` leaves two pieces at `p`, so `p[0]` is lost. The prototype
   tried every piece, which `build_support/search_boundary.rs` forbids. A real
   fix needs an indexed choice.
2. **Resources whose body reads memory.** `CallKeptRanges::direct_ranges` opens a
   held resource only when its whole body is argument-direct. One clause such as
   `owns o->data[0..o->cap]` hides `o->len` as well. The prototype opened every
   held resource at every call, which costs too much.
3. **Reads of memory never written.** `with_selected_read_over_write` follows a
   kept read back only to a stored value. A global with no stored value has
   none, so `g + 1` after a call fails its overflow check even with `owns g`.
   Answering with the earlier read fixed it. The gap exists without this rule,
   for a call that takes a recursive resource.

## What the rule must check

- **Footprint separation is not enough.** If the forgetting is one step, a proof
  can state `separate(statement(k).footprint, memory(*o))` and keep a fact about
  memory it gave away, because the footprint lists declared writes only. The
  frame rule must also require that the caller held that memory at each call.
  The prototype checked this for reads and definedness, not for resource fields
  or `viewable` facts.
- **Exceptional exits must forget too.** The prototype forgot nothing there.
- **Declared writes must survive.** An earlier version replaced the memory
  holding the call's declared writes and so lost them.
