# Lane 2 final report (19:15 UTC): arithmetic tactics

Merged: 3 (#7592, #7618), 176 (#7647), three crashes (#7674), 266 (#7743), 138 and 270 (#7757).
248: #7766 at e03ffcd7 refuses the helper form and ten variants, true twins verify (a loop inside the helper is untested).
#7746 at 3eae8226 cleared; `have g3 == 5 by { close(); }` and `have *o == 5 by { close(); }` restore the two lost claims.
Defects accepting nothing false: panics at arithmetic_domains.rs:88, eval/expression.rs:4904-4912, c/syntax.rs:3462,
substitution.rs:746, execution_value.rs:628, spec/result.rs:761 (older line numbers); internal errors for a `let` in an arm of a
generic `match`, wide-literal ranges, `s.c += (~s.c)`; valid but refused: `(_Bool)p`, `switch (p ? p : q)`, `return G1;` with
`owns *s; owns G1;`, `x = --s.b`; `int *p = a + 9;` past the end is accepted as an initializer.
The reference's "the same truth either way" is wrong for `b == -1` with unsigned `b`.
Generators: claude/soundness-02-fuzzers.
