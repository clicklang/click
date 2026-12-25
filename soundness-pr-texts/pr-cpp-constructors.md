Title: Verify C++ constructors that view a pointer argument or fold at exit, and overrides that inherit a pointer range

Three correct kinds of C++ program were refused:

- A constructor whose contract `views` a pointer argument stopped with an internal error. Opening the constructor's own proof demanded that its object be separate from the viewed memory, which only a call can show. Calls still owe that, and the constructor's body still checks each of its stores.
- A constructor whose proof folds a resource after its last statement was refused with "constructor destination is no longer live". The exchange a proof makes after the return rebuilt the constructor's frame without the record of the object under construction. Three copies of that code did so, for a plain fold, a fold of a named instance, and a tactic that folds; one shared function now restores the whole frame.
- An override that inherits a contract with a range over a pointer, such as `owns p[0..1]`, was refused with "has no element type". Override contracts now get their range types where other contracts do.

Keeping the record does not let an incomplete object pass. Every value field must be written both when the body returns and again after the fold. A constructor that hands a field back unwritten and then folds is refused, and has a test. A constructor that can throw never gets here: the C++ exporter requires `noexcept`.

Each repair has a passing and a failing mdtest.

Design check
- Part: function entry and exit in the kernel (fast); elaboration of contract ranges (fast)
- Why this part: each defect is a step every such proof takes, and nothing is searched
- Fast: no new lookup that grows with the program, facts or resources; the override contracts join a pass that visits each contract once. No scaling test added
- Slow: not touched
- Fact-stable: no fact is read while lowering
- Failure: the existing refusals, such as "constructor must initialize every value field"

Tested: the full gate passes (11,121 unit tests and the 5 fixture tests). Not run: nightly tests, Bitcoin, the C++ projects.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
