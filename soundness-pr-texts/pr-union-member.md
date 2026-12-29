# Bound a pointer to a union member by that member

In a C union, a pointer to one member could be moved across the whole union:

```c
union value { int x; int w[4]; };
int f(union value *a) { int *q = &a->x; q[2] = 1; return 0; }   /* verified; now refused */
```

C treats `a->x` as a single `int`, so `q + 2` is undefined. Click already refused this for struct members and for a union's array members. Only plain union members took the whole union as their bounds. No false value was found through the gap.

Now each member of a union is bounded by its own size, in C and in contracts. This reverses a written choice: a comment in the C parser and `design/pointer-subobject-bounds.md` said union members were not narrowed.

Design check
- Part: C and contract parsing; the kernel's existing bounds check does the refusing (fast)
- Why this part: the parser already wraps struct and array members in the same bounds
- Fast: no new read, index or search
- Slow: none
- Fact-stable: no fact is read
- Failure: the existing refusals, "pointer arithmetic left the pointed-to object" and "reaches outside the 4-byte subobject its pointer designates"

**What it refuses.** Reaching the rest of a union through a plain member, including lending `p[0..4]` from `&a->x`. Use the array member, as in `&a->w[0]`. A byte view (`(unsigned char *)&a->x`) still covers the whole union, as it does for structs.

**What it newly proves.** With `int *r = &a->x`, `r == &a->x` can now be closed.

**One existing test changes**, in its own commit. `c_tagged_union_member_addresses_preserve_member_type_and_offset` spells out the parsed form of a member's address, which now has the bounds around it. The type and offset it checks stay the same.

Tests: three mdtests, two that must be refused and one that must verify. The 52 existing mdtests that mention a union give the same output as before. The full gate passes: 11,485 tests.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
