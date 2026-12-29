# Read resource facts to tell which block a call gave back

A setter frees the block it holds and stores a new one. An old copy of the pointer could still be used:

```c
void set(struct o *o, struct n *q)
{
	free(o->p);
	o->p = q;
}

int f(struct o *a, struct n *q)
{
	struct n *s = a->p;
	set(a, q);
	return s == 0;    /* s points to a freed block; accepted before */
}
```

```
resource held(o: struct o*) {
    field q: struct n*;
    owns *o; owns *(o->p); owns allocation(o->p, 4);
    fact o->p == q;
}
```

The contract says `ensures g.q == q`, about the resource's field. Click compared the cells `o->p` before and after the call, and dropped the resource's own `fact o->p == q`, which ties the two together. So it could not tell whether the old block had come back, and allowed the use.

Now, when that question is open, Click also reads what the resources the call took and gave back state in their bodies. The call took both blocks and they were separate, so if the block it gives back is `q`, the old one was freed. This works for resources with fields, resources that take the block as an argument, and resources nested in others.

Design check
- Part: checking a verified call's effect on heap blocks (fast)
- Why this part: every call that takes one block and gives back another must decide whether the old one was freed.
- Fast: the facts come from the bodies of the resources this call takes or gives back, each found by name. The blocks taken are looked up by address. This happens at most once per call, and only when a pair of blocks is undecided. Scaling test `a_returned_bodys_fact_settles_which_block_is_freed_at_a_bounded_cost`: with 16, 64 and 256 resources kept by the caller, the added work is 290, 298 and 298 units.
- Slow: not applicable
- Fact-stable: no lowering changes. The facts only show that a block is another one, never that it is the same one. `scripts/audit.sh fact-stability` reports 0 failing.
- Failure: the existing refusal, "use of a pointer into a freed allocation"

**Correct programs this refuses.** A call may replace the block and keep the old one inside something else it gives back, without saying so:

```
extern void set(struct o* o, struct n* q, struct z* z) {
    ...
    produces g: held(o);  ensures g.q == q;
    produces bag(z);      /* abstract; holds the old block */
}
```

Using the old pointer is now refused. Name the block in the resource instead: `produces bagn(z, old(o->p))`, or `produces l: lst(old(o->p))` for a list. The same contract with `ensures o->p == q` was already refused.

The same goes for a resource that may hold the old block under a condition, when nothing says which pointer it is about:

```
resource mb(x: struct n*) { if x != 0 { owns *x; owns allocation(x, 4); } }

extern void set(struct o* o, struct n* q, struct n* t, struct n* r) {
    ...               /* takes t's block */
    produces held(o, q);
    produces mb(r);   /* r may be t */
}
```

Using `t` afterwards is now refused, even if the proof has split on `r == t`. Write `produces mb(t)`, or state `r == t` in a `requires` or an `ensures`. With `ensures o->p == q` this was also refused before.

**Still open.** The use is still accepted when only a folded resource's own `fact` ties the copy to the freed block. That happens when:

- the caller never unfolds the resource and has only `requires h.q == s`, or `invariant s == h.q` in a loop;
- the resource is nested in another, and a different call comes between reading the pointer and the setter.

A resource defined by a `match`, or under an `if` not known to hold, states nothing here. Neither does a named resource inside one that has no fields.

In a loop, this pull request catches a setter whose freed pointer is read in the same pass. A copy taken before the loop is caught by the loop change on `claude/soundness-12-loops`; the two merge without conflicts.

Tests: three mdtests (two programs that must be refused, one that swaps two owners and must verify) and the scaling test. No existing test changes. Run on the merge with master `9e5555f7cd`: the full gate (11,495 tests, and the 5 that run separately), 645 nightly expansion, audit and diagnostic tests, the docs check, and the fact-stability and raise-lower audits. Every proof in `design/` gives the same result as before. Not run: the rest of the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
