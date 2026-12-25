Title: Name a by-value C++ record parameter by its declaration
Design check
- Part: C++ lowering (fast)
- Why this part: the front end chooses the name of a parameter's storage; no reasoning is added.
- Fast: one map lookup by declaration for each place a function names; no scan, so no scaling test.
- Slow: not touched.
- Fact-stable: lowering reads no facts.
- Failure: a false claim now shows the goal that failed, not an internal error.

A C++ function that takes a record by value and writes it in its first statement could not be verified if its contract had a `views` clause. Click stopped with an internal error. Any statement before the write avoided it, and the same C program verified.

The first statement also copies the record into storage of the function's own. A proof that the write misses the viewed memory needs a name for that storage before the copy exists. At that point `p` still means the caller's object. C names such storage by the parameter's declaration; C++ had only the text `p`.

C++ record parameters passed by value now have a declaration identity too. Other C++ parameters are unchanged.

Tests: one passing and one failing example, with recorded imports. The full gate passes. Expansion passes at 482 sites in 144 C++ examples, and the raise-lower and fact-stability audits show no new failures. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
