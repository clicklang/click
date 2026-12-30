# Read a bare name in a proof step as the object visible there

A C function can give one spelling to two objects of different types, such as a global `struct pair s` and a local `struct rev s`. Click chose one object when it parsed the proof, so a step at another program point read the wrong field or was refused, and the text `click expand` wrote back was refused too.

A bare C name in a proof step now means the object it names where that step runs: the local while it is in scope, and the global before the local's declaration and after the function's exit.

A step that reads such a name is parsed once for each combination of objects its names have in some scope of the function. The driver picks one reading by looking up the declaration in the state the step runs in. A step that reads no such name keeps its single reading.

Design check
- Part: proof driver (fast). Parsing of a step happens once, before the proof runs.
- Why this part: which object a name means depends on where the step runs, and only the driver knows that.
- Fast: one lookup per contested name, keyed by the name, in the state's visible-declaration index. Scaling test `contested_steps_are_read_once_for_each_meaning`: growing step count, nesting depth, repeated scopes, and names contested in one step.
- Slow: no new search. Expansion writes the same bare name, which reads back as the same object.
- Fact-stable: no facts are read. The program state alone selects a reading.
- Failure: a reading that does not parse is reported only if the step runs where that reading applies.

Known cost: a step has at most one reading more than the number of declarations of the contested names it reads. For one step that reads many such names, declared one after another, parsing is quadratic in their number.

Known limit: names in the header of an `if`, `cases`, `match`, `with`, `branch`, `outcomes` or `loop` in a proof still have one reading, as before.

Checks: `scripts/check.sh` passes on master fed275219f. On master 58c23e2643, `cargo clippy --all-targets -- -D warnings` reported only two errors already on that master, the raise-lower and fact-stability audits of the whole repository showed the same failures as that master (29 and 0), and all `design/` proofs gave the same results. After that only `master` ceef78829a was merged in. Nightly tests were not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
