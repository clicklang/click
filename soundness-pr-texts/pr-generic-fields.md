# Name a generic C++ object's fields without a byte offset

Verifying a C++ class template at an unknown `T` could crash. A field after a `T` has no byte offset Click knows, and the code that writes facts back as Click source asked for one. It now uses the field's symbolic offset, so claims about those fields verify or are refused normally.

The second commit fixes `click expand` for the same classes. The search that carries a field's value past a store wrote the field's address from an internal read, `&load<int32>(...)`, which does not parse. It now keeps the field as written.

```text
Design check
- Part: raising facts to Surface syntax (fast); history-equality search (slow)
- Why this part: both already name the field; they used a byte offset or the lowered read instead
- Fast: one offset comparison per declared field, as before; no new scan or index, so no new scaling test
- Slow: same budget; expansion writes `memory((&(this->a))[0])`, which an author can write
- Fact-stable: no facts read during lowering; audit unchanged
- Failure: the usual refusal in place of a panic
```

Tests: three new C++ mdtests. The full gate passes but for one slow test that timed out and passes alone (it is as slow on master). Fact stability has no failures on all examples and mdtests; raise-lower has none on the examples and the same 29 on the mdtests as master. The nightly suite was not run.

Known gap, not from this change: expanding a proof that uses `p == &b->c[0]` for an array member still fails, in plain C as well.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
