# Read what a folded resource says about a freed pointer

Design check
- Part: the check that a used pointer isn't into a freed allocation (fast)
- Why this part: it decides whether the use is defined, on every path
- Fast: nothing new runs unless the path has freed a block, the existing check found nothing, and the pointer was read from a cell. Then two keyed lookups: the held view that covers the cell, and the one folded resource that view comes from. Only that resource's own clauses are read. No scan of held resources, facts, states or history. Scaling test `a_freed_pointer_check_reads_only_the_folded_owner_of_its_cell` (0, 4 and 16 other folded resources; 2, 4, 8 and 16 facts)
- Slow: no change
- Fact-stable: no change to lowering of program terms. The resource's facts are lowered for this one question and then dropped; none is added to the proof. Fact stability audit: 0 failing
- Raise-lower: no new fact or term reaches the proof. Raise-lower audit: the same failures in `mdtests/` as before the change, none in `examples/`
- Failure: the existing "use of a pointer into a freed allocation"

## The hole

`fact q->next == t` inside a resource with a `field` says what the cell `q->next` holds. While the resource is folded, that fact wasn't used by the freed-pointer check. So this was accepted, although `q->next` is the pointer that was just freed:

```c
free(p); return q->next == 0;
```
```click
resource body(q: struct s*) { field t: struct s*; owns q->next; fact q->next == t; }
... owns b: body(q); requires b.t == p; ...
```

Unfolding the resource first, or writing the same thing as a `requires`, was already refused correctly. I found only undefined behavior this way, no wrong value.

Before #8200, some of these were refused for another reason: Click refused every such resource kept beside a freed block, including the correct ones. #8200 accepts the correct ones, and with them these wrong ones. This change refuses the wrong ones again and keeps the correct ones.

## The change

When a pointer read from a cell is used after a free, and nothing in the proof ties it to a freed block, Click now also reads what the folded resource owning that cell states about it. It covers a plain `free`, a call that frees the block, a loop, a resource a call gives back, and a `match` case the function's premises decide.

A fact inside a folded resource now counts for this check as it does unfolded or in a `requires` (tested for `==`, `or`, `implies` and `exists`).

## What still isn't covered

- **Read, give away, then free.** `s = q->next;`, then the resource is given away, then `t` is freed, then `s` is used. Nothing held then says what the cell was. Master has this gap too. Unfold the resource, and any resource inside it that owns the cell, again just before giving it away, and the use is refused.
- **A pointer read out of a resource inside another one,** with a call in between that replaces its block, such as in a loop. Master accepts this too.
- **A fact that leaves the cell open:** `q->next == t or q->next == 0`, an `implies` whose premise isn't known, or an `exists`. This is how Click treats any such fact, unfolded or in a `requires`, on master too.

## Correct programs this refuses

None found. No error message changes.

## Tests

- Four new mdtests: the wrong form, its correct twin, a resource given back by a call, and a decided `match` case. One new scaling test.
- `scripts/check.sh` passed on the master this was written on (11,401 tests); after merging current master, Clippy is clean and the `design/` proofs give the same results as master. All 2,575 scaling tests pass.
- 7,000 random programs (3,000 with fixed-size blocks, 1,000 with variable-size ones, 3,000 with lists): the same answers as #8200.
- 180 attack programs written against this area: all refused. The forms under "What still isn't covered" aren't among them; they were tested separately.
- `design/`: the same results as #8200. The arena example costs the same in work units.
- The nightly suite wasn't run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
