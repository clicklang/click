# Prove that an int32 pointer index equals its uint64 cast

C adds a byte or `int` count to a pointer as an int32 index, while a cursor formed from a 64-bit offset has its bounds stated on a uint64 index. The library had laws for each index type and none relating them, so this was refused unless the proof split on every value of `n`:

```c
unsigned char *in = p + k;   /* unsigned long k */
in += n;                     /* unsigned char or int n */
return in[0];
```

This adds one theorem for each of the ten element types the pointer laws cover, `uint8_pointer_add_int32_as_uint64` and so on: for `0 <= i`, `p + i == p + (i as uint64)`. Each is proved by induction on the index from the two association theorems, so no axiom is added. The proof of the program above applies the theorem by name.

A negative index is refused, since its cast wraps. Pointers to structs and pointers are not covered, as with the existing pointer laws.

Tests: one accepted mdtest (byte count, `int` count, largest index) and one refused (negative index). `scripts/check.sh` and Clippy pass on this commit. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
