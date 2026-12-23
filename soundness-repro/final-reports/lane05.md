# Lane 5 (18:27 UTC)

#7764 repairs both things #7713 lost and four nightly rb_* mdtests. Still refused though true: copying between two padded
structs owned member by member (way round: `separate`, or own the whole objects), and casting a copied word back to a pointer
when the program stored a literal in it. Heap/realloc/union fuzzer on db0936f8: 1,500 programs, no finding, 3 timeouts.

## Second report, 19:06 UTC

Merged: #7596 (43), #7621 (112, 119), #7642, #7660 (169), #7678 (57, 149), #7696, #7713 (76, 77, 250), #7740, #7753. Queue: #7764.
For the user: 93/167/180 "allow read cost" (claude/soundness-05-unwritten-reads f3764548, needs a rebase); 130
(claude/soundness-05-ended-lifetime-pointers cffc7bb0, old master, may refuse valid C); 155 prototype 326aedee, not for merging.
True programs still refused after #7713 and #7764: a copy between padded structs owned member by member; casting a copied word to a
pointer when a literal was stored in it. #7596 refuses three true claims. More in its message: calloc and memset facts, partly
initialized struct copies, `&mut` of a generic struct local, ownership across a branch-learned `p == q`.
Suspicions: whole-struct assignment through a different struct type skips the partial effective-type check; misaligned access through
`void *` accepted; a freed pointer returned from a call is proved unequal to a fresh malloc (variant of 86).
Random: 5,700 programs, no finding (up to db0936f8). Not verified: nightly and clippy for any of its PRs.
