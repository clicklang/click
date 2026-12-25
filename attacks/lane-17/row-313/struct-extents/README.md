# Extents read from a field of a struct owned whole

The patch for rows 313, 346 and 348 (up to 686a2fc0f7) refused true separations
of a resource that owns `*p` with one clause and reads its extent from a later
field, such as `p->next`: any write ended them. Lane 19 found this through
`mdtests/cpp_record_pointers.md`. `fix.patch` applies on top of
`../instance-moments.patch` and restores master's version of that test.

- `true/`: true claims. All verify with the fix. The `m_plain_*` programs are
  refused by master too.
- `false/`: earlier attacks rewritten with the length in a later struct field,
  and `s4`. All are refused, with and without the fix.
- `known-limit/`: a length read by index from an owned array is still refused.
