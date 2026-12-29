# See that a returned block is not one known under another name

Click could accept a use of a freed block. Suppose a call takes the block at `p` and its contract says `ensures result != x`, where the caller knows `p == x`. The block that comes back can't be the one taken, so `p` and `x` may dangle. Since #8179, Click recognized only `ensures result != p`, under the exact name of the block taken. With the other name, a later `x == 0` was accepted, though it is undefined behavior in C.

```
extern int32* swap(int32* p, int32* x) {
    consumes p[0..1]; consumes allocation(p, 4);
    produces result[0..1]; produces allocation(result, 4);
    ensures result != x;
}
int32 f(int32* p, int32* x) { requires p == x; ... }
```

Click now also asks its equality graph whether the two pointers are known to differ, after the exact lookup. The same question is used for a block held on its own and for one inside a resource, such as a list or a box.

**Still accepted:** `ensures result == x` under `p == x`, where the block came back and stays usable.

**Not covered:** contracts that say only that the two addresses differ as integers. That gap is older than #8179. Nor are blocks in a resource that has a field: Click doesn't yet see that such a block was given up; a separate change covers that.

Design check
- Part: checking a call's resource transfer (fast)
- Why this part: every call that takes an allocation and returns one asks this question
- Fast: the exact stated fact, then the pointer equation of the two pointers in the equality graph, keyed by their classes. No fact about another pointer is read. Scaling test: `a_call_that_returns_nodes_beside_a_list_reads_only_what_it_is_given`
- Slow: not touched
- Fact-stable: lowering is not touched; 0 failing of 1,022,988 lowerings and reads
- Failure: "use of a pointer into a freed allocation"

**Tests:** three refusals (a plain block, a use under the block's own name, a block in a box) and one accepted twin.

**Checks run on 5c6f76a5fc:** the gate (11,484 + 5), Clippy, the scaling tests (2,569) and the fact-stability audit all passed. Of the 192 proof files under `design/`, 164 verify; the other 28 also fail without this change. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
