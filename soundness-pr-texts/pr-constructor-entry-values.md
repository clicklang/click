# Refuse constructor contracts that claim their fields were already written

A C++ constructor starts with its object unwritten. A contract clause that names one field, such as `owns this->y;`, also gave that field a value in the entry memory. The contract could then claim that the field was defined before the constructor ran:

```cpp
struct Pair {
    int x;
    int y;
    explicit Pair(int v) noexcept : x(v), y(v) {}
};
```

```click
Pair::Pair(int32 v) {
    owns this->x;
    owns this->y;
    ensures defined(old(this->y));   // false; accepted before
}
```

A clause that names storage inside the object being constructed now gives it no entry value. `owns *this;` and `owns uninitialized(this->y);` already refused the claim. C functions and C++ functions that aren't constructors are unaffected. No program is known that turns the false claim into a wrong result.

Design check
- Part: entry lowering (fast)
- Why this part: it builds the memory that every constructor proof starts from.
- Fast: compares each clause's own base expression with the constructor's object parameter. It reads no collection of facts or resources and does less seeding than before, so there is no new scaling test.
- Slow: not applicable
- Fact-stable: the choice depends only on the function's interface and the written clause; no facts are read.
- Failure: the existing refusal, "`ensures defined(old(this->y))` failed"

Tests: `mdtests/cpp_a_constructor_cannot_claim_a_field_was_written_before_it.md`.

Run locally:
- the full gate, Clippy and the docs check: pass
- all 182 C++ mdtests, nightly ones included: each gives its expected result
- the named nightly expansion, raise-lower and diagnostic tests: 643 pass
- the fact-stability audit: 0 failures. It lists `rbtree_size_insert_mirrored_double_rotation.click` as not verifying; that proof fails with the same error on a430638ab4, without this change.
- the nightly C++ import tests: 613 of 615 pass. `committed_cpp_project_imports_match_the_pinned_exporter` and `the_installed_cpp_front_end_reproduces_the_committed_imports` fail in the same place on plain 87032bc9fd, because this machine's Clang has a different `limits.h`.

The rest of the nightly suite wasn't run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
