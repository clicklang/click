# Forget writes to memory when a call consumes it

A caller writes `x` and passes it to a call that consumes it. A later call returns the memory unwritten, under a pointer that only a later `ensures` shows is `&x`:

```c
int f(void)
{
	int x = 1;
	take(&x);         /* consumes x */
	int *q = get();   /* produces uninitialized(result[0..1]) */
	same(q, &x);      /* ensures a == b */
	return x;         /* reads unwritten memory; accepted before */
}
```

The write `x = 1` still counted as evidence at the read, because nothing connected `q` to `x` when `get` returned.

Now the call that consumes the bytes drops that evidence, as part of its own step. The bytes count as written again when a clause or a resource hands them back written, when the program stores to them, or when a stated value covers them. For a returned resource, the call now records what its own clauses hold written, including resources nested in it and behind a guard that is known to hold, so its fields can still be read before an `unfold`. This replaces a special case that tried to match returned pointers with consumed memory after the call.

Design check
- Part: call transition (fast)
- Why this part: every call that consumes memory must record that it no longer knows its contents.
- Fast: the consumed ranges come from the call's own contract; each is looked up by its address and its equal spellings in the written record. Scaling test `a_call_forgets_writes_in_what_it_consumes_without_visiting_others`, with 16, 128 and 512 unrelated writes. For a returned resource, each clause of its body is evaluated once and no definition is opened inside itself. Scaling test `recording_the_bodies_a_call_returns_is_linear_in_their_clauses`, with 8, 32 and 128 bodies and nesting depths.
- Slow: not applicable
- Fact-stable: facts only supply other spellings of a consumed address, whose evidence is dropped. This can refuse a later read; it does not change a term. The guard of a returned resource decides only whether its clauses are recorded.
- Cost: in a function that passes 1, 4 or 16 fields to a call and gets them back, each round trip through a folded resource takes 5% to 8% more work units.
- Failure: the existing refusal, "read of uninitialized storage"

**Correct programs this refuses.** There are two kinds.

1. If the later call returns the memory *written*, and only a call after that shows it is `x`, reading `x` is refused:

```c
take(&x);
int *q = get();   /* produces result[0..1] */
same(q, &x);
return x;         /* refused */
```

Read `*q` instead. `mdtests/a_local_a_later_call_places_is_read_through_the_returned_pointer.md` shows it. The same program was already refused if `x` had not been written before the call.

2. If a call returns a local's field folded two layers deep, and one of the layers has named parts, reading the field before unfolding it is refused:

```
resource inn(b: struct box*) { owns b->p; }
resource v(b: struct box*) { field k: int32; owns inn(b); }
extern void fill(struct box* b) { consumes b->p; produces h: v(b); }
```

The same happens with `owns w: v(b);` inside an unnamed resource. Unfold both layers right after the call instead. One named layer, or several unnamed ones, can still be read while folded.

**Still open.** Memory held in a recursive resource such as a list has no range that names it. If one call takes the list and a later one returns part of it unwritten, an earlier write still counts. The language reference says so.

Tests: nine mdtests (three programs that must be refused, six that must verify) and the two scaling tests. The full gate passes: 11,515 tests.

Existing tests: `unwritten_bytes_returned_through_a_result_leave_the_taken_value_partial` now performs the step of the call that takes the bytes before it returns them, because that step is what drops the evidence. Its cases and assertions are unchanged. Two other tests lose an argument that the function they call no longer takes.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
