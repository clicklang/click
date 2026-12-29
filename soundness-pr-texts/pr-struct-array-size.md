# Give `sizeof` an array of structs its real size

Click computed `sizeof(a)` as 0 when `a` is a declared array of structs, so a call such as `memset(a, 0, sizeof(a))` was taken to write nothing.

There were two causes. An interned struct type carries no size, and `sizeof` of an array multiplied that 0 by the length; the size now comes from the struct's declaration. Separately, `*a` of a two-dimensional struct array, and `*&a`, were taken for one struct instead of a whole row; `sizeof` of those is now refused as unsupported, and `__typeof__` gives the row's type.

Three mdtests cover the correct sizes and the two wrong claims; each fails without the change. The size Click computes was compared with gcc's for about 130 C forms: each is now equal or refused.

Checks: gate suite 11,566 passed. Clippy reports two warnings in test files this change does not touch; both are already on `master`. Eight json-c integration proofs and three of the Linux rbtree ones still verify. Nightly tests were not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
