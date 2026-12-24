A correct program that holds a list next to an unrelated unwritten buffer stopped with an internal error:

```
could not project folded resource facts
could not evaluate resource `list` argument 0
undefined behavior: read of uninitialized storage
```

```c
struct node { struct node *next; };
int g(struct node *h, unsigned char *b) { if (h->next) { return 1; } return 1; }
```

Here `g` holds `owns list(h)` and `owns uninitialized(b[0..4])`. On the `h->next != 0` branch, Click looks inside the folded `list(h->next)` and evaluates its argument `h->next->next`. The pointer was loaded from memory, so nothing in its spelling shows that it is apart from `b`, and the read had to prove that its cell was written. The same thing stopped a list held at function entry (`owns list(*q)`) and an explicit `unfold(list(h->next))`.

## The change

When Click opens or observes a resource that is already held, it assumes what the resource's fold established (`assume_held_resource_domains`). That assumption now includes that the cells read by the body's operands were written.

**Cells that count as written:** only those read to evaluate the body's own operands, meaning the arguments of contained resources and the addresses and bounds of contained memory. In `owns *p; owns list(p->next);` that is `p->next`.

**Cells that do not:** every other cell of the body, such as `p->v`. A program read of any cell, a new fold, a contract clause, and `unfold` of a body that is already open all owe what they did before.

**Why this is justified:** a fold evaluates the same operands without the assumption, so it is refused if one of those cells may be unwritten. While the resource is held, nobody else can change its cells.

**Lists received from a contract:** a parameter's `owns list(h)` is supplied by the caller, who can hold it only by folding it or by receiving it from someone who did. An `extern` function's `produces list(...)` is trusted for this, as it is for everything else it states.

This does not rely on a fold checking the rest of the body. It currently does not check that cells like `p->v` were written. That is a separate known problem, and this change neither fixes nor widens it.

## Tests

- Must pass: `a_folded_list_is_observed_beside_unwritten_bytes`, `a_held_list_is_read_at_entry_beside_unwritten_bytes`
- Must fail: `a_list_is_not_folded_over_a_link_nobody_wrote`, `opening_a_list_does_not_make_an_unwritten_payload_readable`, `observing_a_list_does_not_make_a_buffer_beside_it_readable`

## Checks

- `scripts/check.sh`, C++ included: passed (10,975 tests, plus the five mdtest and example runs).
- Clippy (`--all-targets -D warnings`): fails on one line already on master, `src/scaling_tests/kernel/tests/execution_tests.rs:662` (`needless_borrows_for_generic_args`). With only that lint allowed, it is clean.
- All 8,195 mdtests, nightly ones included, before and after the change: the only verdicts that differ are the two new must-pass tests. This compared f077413964 with this commit, before it was rebased onto 9f9771bf1f.
- The binary-tree example with an unwritten buffer added to `tree_is_leaf` goes from the internal error to 9 of 9 proofs.
- Smart tactics and whole claims in the two must-pass tests expand, and the results verify.
- Not run: the other nightly tests and the audits.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
