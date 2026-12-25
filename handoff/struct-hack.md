# Keeping struct-hack contracts (later step after row 351)

Row 350 refuses a contract that owns, views or claims part of a member its
block cuts short. `struct-hack-prototype.patch` tries to keep that code: a
clause gives, and its caller owes, only the bytes of its range.

With row 350 alone the callee still draws the false conclusions below. That is
sound there, because every caller must show the whole member.

- Base: ed28584d6d + `row-350.patch` + `row-351.patch`. Not a finished change.
- Known hole: `C_hq` and `C_hqlocal` are accepted. The cause is not known.
- Newly lost: `requires q == &n->s; requires defined(&n->s)`, then `q->b + 3`.
- `H_defz` and `H_defzuse` stay refused: a claim about a nested member covers
  the whole outer member.
- No gate, audit or cost run was done.

`struct-hack-programs.txt` holds the programs: `=== name true|false`, the C
file, `---`, the contracts (put `verifying "t.c";` first). `H_` names are the
seven correct programs, `C_` names test what a callee may conclude.

| Program | Claim | ed28584d6d | + row 350 | prototype |
| --- | --- | --- | --- | --- |
| H_own2 | correct | ok | refused | ok |
| H_own2skip | correct | ok | refused | ok |
| H_nown2 | correct | ok | refused | ok |
| H_inx | correct | ok | refused | ok |
| H_defz | correct | ok | refused | refused |
| H_defzuse | correct | ok | refused | refused |
| H_view1 | correct | ok | refused | ok |
| C_hd | false | ok | ok | refused |
| C_hq | false | ok | ok | ok |
| C_plus6 | false | refused | refused | refused |
| C_local | false | refused | refused | refused |
| C_hqlocal | false | ok | ok | ok |
| C_plus2 | false | refused | refused | refused |
| C_idx | false | refused | refused | refused |
| C_ens | false | ok | ok | refused |
| C_ensq | false | ok | ok | refused |
| C_wcover | false | refused | refused | refused |
| C_plus1 | correct | ok | ok | ok |
| C_read | correct | ok | ok | ok |
| C_sel | correct | ok | ok | ok |
| C_free | false | refused | refused | refused |
| C_eq | false | ok | ok | refused |
| C_loop | false | refused | refused | refused |
| C_ret | correct | ok | ok | ok |
