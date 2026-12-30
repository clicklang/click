# Read a bare C name as the object visible where it is read

A C function can give one spelling to objects of different types, such as a global `struct B g` and a `static struct A g` in a block. Click gave each spelling one type for the whole function, so a contract or a proof step could read one object at the type of the other. For a function that stores 7 in the global `g.x`, `ensures g.x == 9` verified and `ensures g.x == 7` was refused.

A bare C name now means the object it names where it is read, at that object's own type.

## Contracts and proof steps

- A contract reads a file-scope object at its own type.
- A proof step reads the object visible where the step runs: the local or static while it is in scope, and the global before that and after the function's exit.
- A step that reads a shared name is parsed once for each combination of objects its names have in some scope of the function. The driver picks one reading by looking up the declarations in the state the step runs in. A step that reads no such name keeps its single reading.

## Headers

The headers of `if`, `cases`, `match`, `with` and `loop` have readings too, one for each `if` of an `else if` chain. They share one parse of their nested steps, so deep nesting adds no readings.

An `ensuring` clause is read where the arms rejoin, not where the header is, so one whose readings differ is refused. This is a new rule. A clause that does not read the shared name is not affected. Ways round, all tried:

- Leave the fact out of `ensuring`: state it in a `have` before the `if`, where it still holds after the join, or finish the proof inside each arm.
- For a file-scope object, write its source alias in the clause: with `verifying "e.c" as c;`, `ensuring { fact c::s.a == 1; }`.

## Loop clauses

A loop clause is lowered before there is a state to look names up in. It took a hidden global's type for an integer, so `invariant s < 5` was accepted for an `unsigned s` of 4000000000 that hides a global `int s`. It now uses the scope of the loop.

## Static matrices

A static matrix that hides a global is read by its own shape, so `have s[1][0] == 7` works in its block whatever the global's shape is.

## Two statics

Where only statics share a spelling, a contract names the first one, now at that one's type.

## Compared with master

- Two authors' generated programs, about 9,300 in the second set: no wrong program that master refuses is accepted, and 263 wrong ones that master accepts are refused.
- The second set gains about 470 correct programs and loses 44, all by the `ensuring` rule. Finishing the proof inside each arm verifies all 44.
- The first author's sets: contracts and proof steps, loop clauses (945), two statics (128), matrices and records hiding a global of another shape (480): none newly refused, 111 newly accepted. Headers: 2 of 784 newly refused, both by the `ensuring` rule.

Design check
- Part: parsing and the proof driver (fast)
- Why this part: which object a name means depends on where the step runs, and only the driver knows that
- Fast: one lookup per shared name, keyed by the name, in the state's index of visible declarations. Scaling test `contested_steps_are_read_once_for_each_meaning`: step count, nesting depth of steps and of each header, `else if` chains, repeated scopes, and shared names in one step
- Slow: no new search. Expansion writes the same bare name, which reads back as the same object
- Fact-stable: no facts are read. The program state or the loop's scope alone selects the object
- Failure: a reading that does not parse is reported only where the step runs in a state that selects it. An `ensuring` clause that cannot tell the objects apart names them


Known cost: a step has at most one reading more than the number of declarations of the shared names it reads. For one step that reads many such names, declared one after another, parsing is quadratic in their number.

Known limit, as before: a loop invariant cannot read a local struct that hides a global integer. It is refused.

Checks: `scripts/check.sh` passes on master a8944eca49. Clippy and `rustfmt` pass on this head. Merged with master 75ebbf8352, the raise-lower and fact-stability audits show the same failures as that master (18 and 0), and all 201 `design/` proofs give the same results. `click expand` was run on 65 steps of the new passing tests, and each result verifies. Nightly tests were not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
