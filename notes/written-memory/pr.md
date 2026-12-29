# Draft pull request text

Not opened. The change waits for the user to accept the rule.

**Title:** Require written bytes for plain `owns` in a resource body

---

A resource body's plain `owns` clause now means that its bytes have been written. Memory that may be
unwritten says `uninitialized(...)`, as in a function contract. `fold`, `create`, a call, a loop and a
return all check it, so opening a resource can no longer make an unwritten byte readable.

Before this, Click proved that `f` returns 1. Built with clang 18 at -O1, it returns 0:

```c
int get(int *p) { return *p; }
int f(void) { int x; int a; int b; a = get(&x); b = get(&x); return a == b; }
```
```
resource box(p: int32*) { owns *p; }
int32 get(int32* p) { owns box(p); ensures result == old(*p); ensures *p == old(*p); }
```

## What changes

- **Calls.** A callee that gives bytes back unwritten now ends the caller's record of them under every
  equal name, `p + j` included.
- **`memset`** consumes its destination `uninitialized(...)` and produces it written, so a caller can
  fold or lend the memory afterwards. `memcpy` keeps its contract; its destination counts as written
  when it is named as bytes and every source byte is shown written.
- **Existing proofs.** 39 checked-in files now say `uninitialized(...)`: 33 mdtests, 3 examples, 2
  design proofs and one cJSON proof. Eight more mdtests change for other reasons. One of them changes
  its C, and its old program is kept as a new test. No C under `examples/`, `design/` or
  `integrations/` changes.
- **Tests.** 223 new mdtests, most of them pairs: one program that must be refused and one that must
  verify.

## Correct programs newly refused

- Folding a buffer that is only partly filled under `owns d[0..cap]`. Write
  `owns d[0..len]; owns uninitialized(d[len..cap]);`.
- Folding, lending or reading memory under a name other than the one written, where only a fact says
  the two are equal. Use one name.
- `memcpy` into an `int` array or struct followed by a fold that promises written values. Name the range
  as bytes.
- Some loops that copy partly unwritten bytes. For two shapes I found no way round in the proof alone.

## Cost

The 171 example and integration files that verify by themselves take 0.9% more work. `owned-vector`,
whose proof changed, takes 19% more. The largest increases for a single step beside 128 unrelated
resources are 14% (a call beside resources holding pointers) and 12% (a call handing over a resource
beside `uninitialized(...)` clauses). Unfold and fold cost about 6 units more for each unrelated
`uninitialized(...)` clause held, against 2 before, and a fixed 25,000 units beside a folded resource
that says `uninitialized(...)`.

## Design check

- Part: fast.
- Why this part: every `fold`, call, loop and return must know which bytes are written.
- Fast: each step looks up the written claims of the clauses it touches, by base. The growth tests are
  in `src/scaling_tests/kernel/primitives/initialized_bytes/tests.rs`,
  `src/scaling_tests/kernel/primitives/resource_cells.rs` and
  `src/scaling_tests/kernel/functions/verified_call_initialization_tests.rs`. A loop start passes once more over the memory it holds, as it already did twice. One
  case still visits equal pointers: folding an element that no clause claims written.
- Fact-stable: `scripts/audit.sh fact-stability` over the mdtests finds no goal whose term depends on
  facts.
- Failure: "holds ... as initialized memory, but this function has not initialized every byte of it",
  and the way to write it with `uninitialized(...)`.

## Checks

- The gate's test suite and Clippy pass, and so do the scaling tests outside the gate.
- Before the last merge with master, nightly tests by name: 243 Rust and example tests closest to the change. All pass but
  `charon_vector_loan_proofs_expand_and_replay`, which fails the same way on master 5976a08b98.
- Every `design/` proof has the same verdict as on master.
- The raise-lower audit over the whole repository (can each fact of a proof be written back as source)
  fails 37 facts of 201,944, all of them failing on master 9e5555f7cd too, which fails 38.
- Not run: the rest of the nightly suite, and `click expand` on every proof.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43JH6tR73ErvGmvyHSt
