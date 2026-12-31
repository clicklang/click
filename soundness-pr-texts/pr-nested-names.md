# Refuse freed pointers that a resource names inside a case, in a later field, or by address

After a call or a loop that may free a block, Click refuses the block's other names. These names were missed, and the pointer was still accepted, which could prove a false claim:

- one stated by a resource inside a resource, as `owns blk(o->p, q)` where `blk` states `p == q`, in an open or a known case;
- one for a pointer that is not in the first field of its struct, stated in a case;
- one stated as `address(o->p) == address(q)`.

Loops over a resource with an open case had another fault. The name that the cell had before the loop was taken as showing that its block is still held, although a pass may have replaced the block.

**Fix.**

- The facts of every body on the way to the block are read, and one body may name the block by what another names.
- An address, a cast or a sum in a `fact` is read as a name, not only a cell or a field.
- To show that a block is still held, only names that the held resource states now count, not those a cell had before.

```text
Design check
- Part: resource transitions at a call and a loop, marking freed blocks (fast)
- Why this part: a missed mark accepts a wrong program, so every call and loop that gives up a resource needs it
- Fast: for each name of the block, one lookup by its address class in the facts of each body on the way to the block. The bodies are those the call or loop is lent, no more than before. `the_names_resources_inside_a_case_give_cost_what_the_call_is_lent` measures sizes 2, 8 and 32 of names, blocks, resources kept, and depth
- Slow: no change
- Fact-stable: lowering is not touched. The marks refuse uses only
- Failure: "use of a pointer into a freed allocation", as before
```

**What is refused now.** Two more groups of programs, written separately and compared with earlier versions of `master`:

- In the first, 227 wrong programs that `master` accepts are refused. 114 more programs are refused. 104 of them state an impossible distance of 2^63 bytes between two pointers. The other 10 are correct: a pointer at the exact end of the freed block, where a live neighbour begins, read from a field only after the call, with a store to another object before the call. (Corrected after the merge: this said that no such program was lost.)
- In the second (12,403 programs), 776 more wrong ones are refused. 128 correct ones are refused too, all of one kind: a pointer one past the end of a live object, stated to be where the freed block starts. `docs/concepts/undefined-behavior.md` lists that limit, and `master` refuses such a program already where the resource states the fact directly.
- No wrong program is newly accepted in either.

**Still accepted, on `master` too.** Where only the caller's `requires b->r == b->p` names the block, `b->r` is inside a folded resource, and the function stores to another object of the same struct before the call. About 77 programs tried to get a false `ensures` from this, and none verified. `docs/concepts/undefined-behavior.md` lists it as a gap.

A name stated only by address at a distance, as `address(o->r) == address(o->p) + 4u64`, is not followed either.

**Tests.** Eight mdtests: five wrong programs that a build of #8325 accepts, and three correct ones that stay accepted.

**Checked.**

- On an earlier `master` with #8328: the fast gate passes (11,711 tests); fact-stability has 0 failing; raise-lower has 22 failing of 171,844, none in the new mdtests. Clippy and `rustfmt` pass on this head.
- 9,453 generated programs, against a build of #8325: no correct one is lost, and 6 more wrong ones are refused.
- 688 `design/` and `examples/` files give the same result as an earlier `master`.

**Not run.** The nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
