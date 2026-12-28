# Draft pull request text

Not opened. The change waits for the user to accept the rule.

**Title:** Require written bytes for plain `owns` in a resource body

A resource body's plain `owns` clause now means that its bytes have been written. Memory that may be
unwritten must say `uninitialized(...)`, as in a function contract. `fold`, `create`, a call, a loop
and a return all check it, so opening a resource can no longer make an unwritten byte readable.

Before this, Click proved that this function returns 1. Built with clang 18 at -O1, it returns 0:

    int get(int *p) { return *p; }
    int f(void) { int x; int a; int b; a = get(&x); b = get(&x); return a == b; }

with `get` holding `resource box(p: int32*) { owns *p; }`.

- **Existing proofs.** 39 checked-in files now say `uninitialized(...)`: 33 mdtests, 3 examples, 2
  design proofs and one cJSON proof. No C under `examples/`, `design/` or `integrations/` changes.
- **`memset`** now consumes its destination `uninitialized` and produces it written.
- **Calls.** A callee that gives bytes back unwritten now takes the written record from every equal
  name for them, `p + j` included (row 427).
- **Tests.** 219 new mdtests, most of them pairs of one program that must be refused and one that
  must verify.
- **Cost.** The 171 example and integration files that verify by themselves take 0.8% more work.
- **Still refused, though correct:** some programs that master accepts. The user has the list.

Design check
- Part: fast.
- Why this part: every `fold`, call, loop and return must know which bytes are written.
- Fast: each step reads the written claims of the clauses it touches; the growth tests are in
  `src/scaling_tests/kernel/primitives/initialized_bytes/tests.rs`. A loop start also passes once
  over the memory it holds, as it already did twice. One known remainder: unfold and fold cost about
  6 units more for each unrelated `uninitialized(...)` clause held (2 on master).
- Fact-stable: `scripts/audit.sh fact-stability` over the mdtests finds no goal whose term depends
  on facts.
- Failure: "holds ... as initialized memory, but this function has not initialized every byte of
  it", and the way to write it with `uninitialized(...)`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43JH6tR73ErvGmvyHSt
