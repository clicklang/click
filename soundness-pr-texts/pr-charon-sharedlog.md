# Repair two Rust nightly tests and the shared log proof

```text
Design check
- Part: elaboration of a contract clause, and the check of a generic trait's interface
- Why this part: it is where the clause is typed and refused; no reasoning is added
- Fast: one lookup of a name's declared type; no facts, states or resources are read
- Slow: none
- Fact-stable: the type comes from the declaration, never from a fact
- Failure: names the generic interface, says to use an instance's block, and gives the reason
```

Three proofs or tests that passed until recently, each with its own cause.

**A clause that reads an abstract type as an integer** (`charon_generic_trait_instances_refine_their_interfaces`, since #7948). In `trait Scale<T>`, a clause such as `ensures result == x + 1` cannot hold for every `T` and is refused. Debug builds stopped at an internal assertion instead, because the assertion's own reading of the clause did not find that `x` has type `T`. It now reads the type from the declaration. The refusal also says again that such a clause belongs in an instance's block, advice that was lost when the clause began to be refused earlier.

**A missing `Copy` bound** (`charon_generic_structs_pass_through_calls_and_loops`, since #8005). The test's contract for `looped` left out the `T: Copy` its Rust source has. Type parameters with the same name are now told apart by that bound, so the contract no longer matched. The test now states it.

**The shared log proof** (`design/concurrency-composition/shared_log.click`, since #8046). The end of `vector_push` needs the buffer to be separate from the vector's fields, which Click no longer derives there. The proof now applies the lemma that the file's other functions already use.

No test is weakened and no other proof changes.

## Tests

The full gate, Clippy and the docs check pass on this branch merged with master 1bc8faad6e. The repaired Rust tests and the 11 `frozen` example tests pass on the branch itself. 51 generic, trait and `Copy`-bound Rust tests and the fact-stability audit ran on an earlier `master` with the first two repairs; the audit reports one failure, which `master` already had. The rest of the nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
