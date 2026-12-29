# Keep a pointer whose member a loop takes the address of

A loop that takes `&s->tail` made Click forget the pointer `s`, as if the loop might have changed it. Ordinary code was refused:

```c
for (i = 0; i < 2; i++) { fill(&s->tail, 5); }      /* "pointer arithmetic left the pointed-to object" */
```

The only way round was `invariant s == old(s);`. `&s->data[i]`, `&a[i]` and `&s->len` had the same problem. They are computed from the value of `s` and expose no storage of `s`, so the loop now keeps it.

## What it costs

**One proof in the repo stops verifying:** `a_parent_word_frames_across_a_child_store_in_a_loop`. Two of its `deduce` steps relied on the loop having forgotten a pointer. **Way round:** name one more premise, `at(before_store, gparent->rb_left == parent)`. The first commit does that; the new proof also passes on master, and expands to one that verifies. The old proof is kept, unchanged, on a loop that also takes the pointer's own address. One raising test (`a_rewritten_word_through_a_loaded_address_keeps_its_version`) needs a pointer the loop forgot, so it now reads that loop; its assertions are the same.

No other mdtest or example changes verdict (8,093 files). That was measured before the change moved to current master; the gate below repeats it for the mdtests. Nor does any proof in `design/` that verifies on its own (164 files), nor the Rust Adler-32 project there, assembled by its script.

## How it works

Under an `&`, a variable below a load (`*s`, `s->f`, `a[i]`) is only read. It still counts as possibly changed when it names an array or a struct, because those stand for their own address, and whenever the loop also takes `&s` itself or writes through a pointer that already holds it.

## What was checked

Generated programs, against master: 33 correct ones verify that didn't (30 in C, 3 in C++), and none of 129 wrong ones does. The wrong ones include:

- `&s->data[i]` given to a call that stores through it, then a claim that the element kept its value;
- a pointer to `s`, or an integer holding its address, taken before the loop and used to change `s`;
- a local struct, array or union whose member is changed through its address;
- in C++, a member changed through a reference taken before the loop, and through a reference parameter.

Of the wrong ones where `s` is changed through a pointer taken before the loop, most are refused by an older check, before this rule matters. Two wrong programs that do reach it are regressions here: `a_loop_addresses_a_member_of_a_pointer_another_pointer_moves` and `a_loop_that_addresses_an_element_may_still_change_its_index`.

## Which were not tried

New Rust programs: Charon isn't installed where this ran, so `&mut` of a reference is untested. The captured Rust proofs in the repo verify as before. A C++ reference to a pointer can't be written: the C++ front end refuses it. A wrong program that gives `&p` to a call which changes the pointer `p` is refused, but by an older check on what a pointer points to, so it says nothing about this change; the same call on an integer index is refused for the right reason.

## Design check

- Part: loop heads (fast), finding the variables a loop may change through an address.
- Why this part: every loop needs the set before its body is checked.
- Fast: one walk over the loop body's expressions, as before, then one lookup by name for each variable found. Scaling test `finding_the_locals_a_loop_body_addresses_reads_each_expression_once` counts the expressions it reads under an `&`: 33, 65 and 129 for an address 16, 32 and 64 loads deep; 48, 96 and 192 for 16, 32 and 64 statements.
- Slow: nothing.
- Fact-stable: no lowering changes, and no fact is read.
- Failure: a loop that may change the variable refuses as before, with the unproved claim.

## Testing

`scripts/check.sh` passes, without the Rust (Charon) suite: Charon isn't installed where this ran. The run took longer than ten minutes. Clippy passes. All 3,139 scaling tests pass, including the nightly ones. The rest of the nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
