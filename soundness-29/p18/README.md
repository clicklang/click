# Row 350 (handoff/row-350.patch in b97faf7861, on ed28584d6d)

`a.py BASE,NEW [regex]`: hand-written programs. `rn.py BASE,NEW A:B`: random nested structs, member paths and block sizes.
`md.py BASE,NEW REGEX`: runs the repository's matching mdtests on both and prints those that differ.
`F` programs form a pointer past the block, `T` are correct, `P` hold the named member but not the larger one around it.
`F_not_27`, `F_not_4` are labelled wrongly: `not defined(n->z)` is true there. `F2_eq_8` is row 351.
`F_ownpart` alone forms nothing false; its caller is held to the whole member.
