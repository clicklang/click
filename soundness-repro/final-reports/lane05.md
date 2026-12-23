# Lane 5 (18:27 UTC)

#7764 repairs both things #7713 lost and four nightly rb_* mdtests. Still refused though true: copying between two padded
structs owned member by member (way round: `separate`, or own the whole objects), and casting a copied word back to a pointer
when the program stored a literal in it. Heap/realloc/union fuzzer on db0936f8: 1,500 programs, no finding, 3 timeouts.
