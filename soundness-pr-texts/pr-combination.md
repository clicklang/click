Bytes nobody wrote could be read as written when a program or contract named them another way, or when a call had handed them back unwritten. `click verify` then accepted a false claim. A read that partly overlapped a stored value also skipped the bounds and initialization checks every other read makes. This replaces #7827, whose changes it contains, and closes the hole #7880 opened.

```c
int f(unsigned char *p, unsigned char *z)
{
	int r = z[1];
	int k = 0;
	if (r < 5) k = k + 1;
	if (r >= 5) k = k + 1;
	return k;
}
int main(void) { unsigned char a[4]; return f(a, a); }
```

With `owns uninitialized(p[0..4])`, `requires z == p`, and the proof `fold(buf(z)); unfold(buf(z));`, Click proved `result == 1`. Compiled with `clang -O2`, `main` returns 0.

**Causes.**
1. Unfolding a resource names its cells, and a named cell counts as evidence that its bytes were written. Naming skipped unwritten storage only under the pointer's own spelling.
2. A call that produces `uninitialized(...)` left the record of what was written there before it.
3. A function returning `owns p[..]` was not asked to have those bytes written.

**Fix.**
- A cell stays unnamed when a stated equality puts unwritten bytes in it, at the same address or a constant distance away. Reads and call arguments follow the same equalities, and count each byte as written under any equal name.
- A call returning bytes unwritten forgets every earlier write to them, under every name the facts give. When only its `ensures` can place them, it forgets the writes to all the memory it consumed, through stored pointers and nested resources too. It uses the footprint the call already computes. A list has no such footprint, so the call drops every written record that may lie in one.
- A function returning `owns p[..]` must have those bytes written. A byte written again counts, and so does a range of unknown length that starts after the unwritten byte.

These land together: the first alone makes programs reachable that the second must refuse.

**Still open.** Each of these is still accepted, on `master` too:
- Unwritten bytes folded into a plain clause and handed on, including a function that returns `owns box(p)` over them. A separate fix is in progress.
- An equality at a variable offset: with `k == 2` and `z == x + k`, the byte is not found. File-scope objects are affected too, such as `r == &gg + i`.
- A returned pointer displaced from its argument, such as `result == a + 2`.
- Unwritten bytes can still be lent to a call or returned as written through a pointer whose only link to them is a chain of stored pointers (`oo == o; o[0] == p; q == oo[0]`), and read through it when the unwritten range has a variable length.
- Memory given up in one call and handed back unwritten by a later, assumed one, when only `ensures result == o` says it is the same memory. The earlier write still counts.
- One byte of an `int` handed back unwritten, when it isn't the first: the function can still return `owns *p`. A call that changes such a byte also leaves the old `int` value believed; that is a separate defect with its own fix.

**Cost.** A range written in several pieces is checked byte by byte, up to 4,096 bytes: about 25 to 35 ms at that size, not measurable at 256.

**Newly refused.** `master` accepts these correct programs.
- After a call that consumes a list and returns bytes unwritten: a read of other memory that began unwritten and was written since, once the caller no longer knows its value. No mdtest or example contract does this.
- Bytes written through separate equal pointers, then read as one wider value through a pointer that was folded.
- A byte written again through its own pointer after a call un-wrote it through an equal one, then read as part of a `short`.
- One byte written through a variable index, such as `z[k] = 1` with `k == 3`, then the whole element read through its own pointer. #7827's branch already refuses it.
- `memcpy`, or a copy with a `representation(...)` postcondition, of a range that a call returned unwritten and that was only partly written since, when the source or destination is a pointer parameter; for local or `malloc` memory, only when the copy names it through an equal pointer, and then the read afterwards is refused. Copying only the written bytes verifies. `master` already refuses this copy when the range started unwritten.
- Two or more `int`s written through `r` with `r == q + 1`, then returned as part of `q`. One `int` or bytes verify.
- Returning a global while another parameter's unwritten range has a variable length (`owns uninitialized(r[0..n])`), or while memory obtained unwritten from a call was given away again unwritten. With a fixed length, written first, or both held separately by plain clauses at entry, these verify.
- A function that owns a global it does not write, takes memory inside a named resource, and passes that memory to a call whose contract says `produces uninitialized(...)`. Cleanup that ends in a plain `free`, a release function or a verified helper verifies.
- `consumes r[i..i+1]; owns r[j..j+1];` with variable `i` and `j`, when the consumed element is left unwritten.
- Memory written back through a pointer tied to it only by a variable offset, such as `requires q + i == gb + i`.

Over generated programs, on a92745376e against master 178676e3: of 8,607 correct ones, 43 that `master` accepts are refused and 254 go the other way. Of 9,255 false ones, 121 are accepted against 976 on `master`, none of them new. On the final code, about 1,200 generated false programs and more than 2,000 written by hand to attack these rules were rerun: none is accepted that `master` refuses.

**Tests.** 90 mdtests: 53 must fail and 37 must pass. Scaling tests cover the equality lookups and the forgetting. `RESOURCE_SEMANTICS_VERSION` rises. No checked-in proof changes.

**Checks.** All on the final code, by several sessions; the last commits only merge `master`.
- `scripts/check.sh`: 11,056 tests and the 5 fixture tests pass. Clippy is clean.
- linux-rbtree 13 of 13, json-c 8 of 8, cJSON 30 of 30, and the Bitcoin proofs verify with no proof edits. No measurable slowdown; on cJSON the verifier does 0.001% more work.
- Rust imports, nightly tests included: 437 of 441 pass; the other four fail on `master` too. The slow `adler2` group last ran on an earlier head, with only its known failures.
- 309 programs mixing this with #7910's reads: four verdicts differ from `master`, all false claims now refused.

The rest of the nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
