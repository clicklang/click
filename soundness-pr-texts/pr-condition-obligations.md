# Do not let a pointer operation in a condition prove its own requirement

`p < q` needs both pointers in one object, and `p - q` a defined distance. In a condition, the operation filed that obligation and also added the same fact, and consequences such as `p != 0`, to the path. A branch checks a path's obligations with the path's facts, so the requirement proved itself. `if (x - q == 0)` and `if (x < q)` were accepted for unrelated pointers, also in `else if`, `!`, in `&&` and `||` for a subtraction, and in a `switch` under a proof `if`. The fact stayed after the branch too: a function could state `defined(x - q)` of any two pointers as its postcondition. The first mdtest holds a program that Click proved to return 0 and that returns 1 with gcc -O1.

In a condition the operation now only files the obligation. It keeps the consequences where the distance is known or follows from what is stated. Statements check their requirements at entry, and specifications under the premises in scope, neither with the path's facts; both keep their behavior. Pointer `==` and `!=` are not touched.

Only these two operations were affected among those tried in conditions: overflow, shifts, division, modulo, indexing, pointer addition, float-to-integer casts, uninitialized and freed pointers, and call preconditions were refused already. The C++ and Rust front ends lower neither pointer order nor pointer difference.

An `if` over two pointers now needs what a statement needs: a contract that states `same_allocation(p, q)` or `defined(p - q)`, or a `have` before the branch. No existing mdtest, example or everyday test program is lost.

## Design check
- Part: operator evaluation (fast)
- Why this part: the operation that owes the requirement also recorded it as a fact of its path, so every check of a condition's path saw it as proved
- Fast: no new scan. One query is added to conditions, `pointer_distance_follows`, which the checker already uses: indexed by the pair's address classes, at most four pairs. No new scaling test
- Slow: unchanged
- Fact-stable: known facts only discharge the obligation or add side facts; the term is the same. The fact-stability audit has 0 failures
- Failure: "`branch` is missing condition prerequisite (pointer subtraction requires both pointers in one object, at a distance that fits ptrdiff_t (C11 6.5.6p9)): `defined(x - q)`", and likewise `same_allocation(x, q)` for `<`, `<=`, `>`, `>=`

## Tests
Four mdtests (three refusals, one with the requirements stated) and a unit test that the path's facts do not prove what the operation owes. Ran the library tests with the gate features, Clippy, the docs checks, all examples, and the fact-stability and raise-lower audits. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
