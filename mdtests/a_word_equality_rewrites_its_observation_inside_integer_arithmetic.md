# a word equality rewrites its observation inside Integer arithmetic

`s == a` compares two `uint64` words, so it is filed as the native 64-bit
equality of those words. Each word reads the byte `buf[0]`. The goal
`to_integer(a) + 65536 * to_integer(s) == ...` is an Integer claim, and
`to_integer(s)` sits below its `+` and `*`. `rewrite(s, a)` rewrites each
observation of `s` where it occurs, so the goal becomes a claim about
`to_integer(a)` alone and `close()` proves it.

Before, the rewrite only looked for the word at the root of an observation.
Below arithmetic it fell back to a substitution that did not match the
observed word holding a read, and refused with "equality does not occur in
the current goal". zlib's one-byte checksum proof (`rewrite(sum2, adler)`)
regressed this way once comparisons followed their operands' declared types.
The same proof without the read always passed.

```c filename=a_word_equality_rewrites_its_observation_inside_integer_arithmetic.c
unsigned long f(unsigned long a, const unsigned char *buf) { unsigned long s = (a >> 16) & 65535; a = a & 65535; a = a + buf[0]; s = s + a; return s; }
```

```click
import click::integer;
target "x86_64-unknown-linux-gnu";
verifying "a_word_equality_rewrites_its_observation_inside_integer_arithmetic.c";
uint64 f(uint64 a, const uint8* buf) {
 requires a == 1u64;
 views buf[0u64..1u64];
 ensures true;
} by {
 step(); step(); step(); step(); step();
 have s == a by close();
 have to_integer(a) + 65536 * to_integer(s) == 65537 * to_integer(a) by {
  rewrite(s, a);
  close();
 }
 step_until(function.exit);
}
```

```expect
pass
```
