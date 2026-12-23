# Soundness hunt: what is left to decide

Updated 11:32am Pacific, December 23. Numbers are rows in `SOUNDNESS_LEDGER.md`. "Severe" means a false result was proved
for an ordinary program. Each group is in the order I'd take it. The full nightly suite has not run on any of these fixes unless noted.

## A. Ready, severe, I recommend yes

| Name | Closes | What was wrong | Cost | Where |
| --- | --- | --- | --- | --- |
| forget returned memory | 178, 214 | memory a call hands back keeps its old value | 309 lines, two manual rules; two kinds of proof need one more `have` line | #7746 |
| refuse mixed moments | 103, 137, 140, 212 | a theorem or predicate over two pointers can mix two moments | about 630 lines | #7654, GitHub tests pass |
| name the moment | 72 | "these don't overlap" outlives a change in what is covered | 546 lines, one manual paragraph, 11 proofs edited; after ANY write to memory, even an unrelated one, such a fact about a resource whose size is read from memory must be proved again or stated with `at(...)` | `claude/soundness-17-resource-moments` |
| check callbacks | 142, 211 | a callback can recurse forever and still be proved to return | about 300 lines; no existing file breaks | patch sent to you, branch `claude/soundness-11-hp` not pushed |
| fix slices | 156 | a function reading through a slice keeps its value after a store | 307 lines; needs a Rust rerun on the merged head | `claude/soundness-10-slice-points` |
| mixed comparisons | 256 | a guard mixing signed and unsigned lets a resource speak about memory it doesn't own | 165 lines; C++ and Rust not run | `claude/soundness-13-guard-bounds` |
| allow read cost | 93, 167, 180 | unwritten memory can be read under another address | 106 lines; a read costs slightly more time, no measured slowdown on tests or examples | `claude/soundness-05-unwritten-reads` |
| require views | 147 | a thread may read a global another thread writes | 86 lines, one rule for threaded programs; nothing breaks | `claude/soundness-18-concurrency` |
| refuse counts | 128 | a pure function reading `count(...)` never changes | 18 lines, five tests rewritten | `claude/soundness-10-population-functions` |
| reused addresses | 8, 34, 86, 166, 175 | a new block is assumed never to reuse a freed address | about 200 lines in the verifier, one manual rule, four tests need a line, two old tests change, six kinds of true claim refused; full test run done: everything passes but one of those two old tests | `claude/soundness-06-reused-after-7702` |
| expire predicate facts | 151, 160 | a predicate reading through a cast stays true after a store | about 300 lines; goes in after "refuse mixed moments" | saved patch |
| refuse counted borrows | 182 (last part) | a returned borrow counted with `2 of` can hide | 22 to 40 lines; nothing breaks | held by session 16 |

## B. Ready, not severe, I recommend yes

- **compare linker names** (249, half of 240): #7738, 129 lines, a manual rule; refuses one valid `extern "C"` form.
- **own what you claim is readable** (239): #7777, 90 lines, one manual paragraph; nothing checked in breaks.
- **end locals safely** (56, 114): 302 lines, two rules; needs a merge and rerun.
- **refuse shared literals** (193): about 40 lines, one manual passage; nothing breaks.
- **no steps on library types** (281, first part): 12 lines, one manual sentence; after #7750 merges.
- **`--changed-since` and struct sizes** (209): small; session 7 needs your go-ahead in its own session.
- **fix hidden names** (219): about 250 lines; no wrong result found, so it can wait.
- **require overrides** (68, C++): about 108 lines; breaks no checked-in proof.
- **limit Rust assembly** (257): 158 lines with tests.
- **no `diverges` on a verified C++ function** (134), with two manual sentences on floating-point rounding (191).
- **state pointer distances** (51): 271 lines; six tests and one cJSON proof need edits; needs a merge.
- **bound index laws** (35): about 100 lines; three tests need a `requires`; unfinished.

## C. Not ready, or needs a design from you

- **#7752, one file's contract or theorem used on another file's** (253, 285, severe): breaks a correct Bitcoin proof
  (`SpanReaderRead32.click`) and misses 285 between two units of one project. Needs more work.
- **facts that survive a call, lock or loop** (41): several days; the prototype breaks 22 tests and 28 examples.
- **recursive resources handed back by a call** (269, severe): design in `soundness-repro/269/DESIGN.md`, no fix built.
- **name each instance** (228, severe): #7710 itself accepts a false claim; design in `final-reports/228-design-instance-identity.md`,
  500 to 1,000 lines.
- **dead pointers in contracts and invariants** (130, 271, 278): needs a design.
- **resource bodies that read memory they don't own** (62, severe, second part).
- **`_Bool` bytes** (139, severe): prototype breaks two tests.
- **two locks in opposite order** (217): Click proves a function returns when it can deadlock. Cheapest: document it.
- **`result` as a bound name** (127): #7773, little tested; refuses `let result` in contracts.
- **`defined(p + i)` for unknown bounds** (244, second part): about 25 checks rely on it.
- **mark unwritten memory** (46, 95); **span and vector state** (48, 100); **directory verify and same-named functions** (82);
  **loop entry when run pass by pass** (195); **skipped assembly** (220, prototype).

## D. Small calls on rules and wording

- 7, 52, 75: order of evaluation in C (a 455-line branch exists). 18: NaN bits. 29: missing standard macros. 38, 132: promises made
  to the compiler. 42: null atomic loads. 144: alignment. 155: padding. 168: 2-D rows. 198: functions named like library ones.
- 227, 235, 191: one manual sentence each. 246, 280, 282: Rust and capture settings. 136: goes with "reused addresses".
- Restore the "contract error" heading that #7692 changed; a nightly test expects it.

## E. After today

- Regenerate saved C++ captures: old ones can still prove false claims fixed today.
- Give the next Click release a new version number, so old results aren't reused.
- Tonight's nightly run is the first full test of the last batch of merges. Expect some failures.
- Limit GitHub's build step to two compiles at once: it ran out of memory seven times today.
- #7737 made proving loops automatically about 2.5 times more expensive per invariant.
- Crashes and valid programs refused are in `soundness-repro/final-reports/` and the ledger's "Other notes".

## F. Things that accept nothing false

**True programs our own fixes made harder**
- #7746 and #7762: one more `have` line in a few proofs. #7766: some loops calling an inlined setter through a pointer from a
  contract are refused. #7713: structs with padding copied one member at a time are refused.
- #7737: the Adler proof ran out of budget; #7775 repairs 9 of the 10 failing nightly tests. The tenth
  fails because #7737 also stops one proof that verifies from being expanded (an internal error).
- #7688: a label before a call inside a statement expression is refused; an 11-line repair is on `claude/soundness-03-label-checks`.

**Speed**
- #7767 (merged) repaired a slowdown from #7668. #7705 (275 lines, draft, GitHub tests pass) makes allocation facts cheaper.

**Crashes and internal errors worth fixing first**
- a declared function returning a struct by value; a Rust contract reading a slice field
- Rust: an empty struct as `T` with `&mut T` divides by zero; two `Vec`s with one name; two `?` in one function
- ranges over 2^32 bytes; `s.c += (~s.c)` on a bit-field; a `let` in an arm of a generic `match`
- valid C refused: `(_Bool)p`, `switch (p ? p : q)`, `x = --s.b` on a bit-field

**One suspicion never confirmed:** `p < p + 1` seems to be proved for every pointer.
