# A formatted length's trailing zero pieces stay inside one canonical cast

`snprintf`'s contract states its result as the sum of its pieces' lengths
converted to `int32`. Here the three `%s` pieces are empty strings, so the sum
is `decimal_length(value) + 0 + 0 + 0`. The conversion of a 64-bit sum to its
low 32-bit word moves the trailing literals out of the conversion as one
offset, and a zero offset disappears. It moves the whole trailing chain,
not only the last literal, so the term it builds is a fixed point: raising
the call's result fact and lowering it back gives the same term
(`docs/internals/raise-lower-principle.md`).

```c filename=empty_pieces.c
int snprintf(char *buf, unsigned long size, const char *fmt, ...);

int empty_pieces(char *buf, int len, unsigned int value)
{
	return snprintf(buf, len, "%u%s%s%s", value, "", "", "");
}
```

```click
import click::c::string;
import click::c::stdio;
target "x86_64-unknown-linux-gnu";
mode "kernel";
verifying "empty_pieces.c";

int32 empty_pieces(char buf[], int32 len, uint32 value) {
    requires 1 <= len;
    requires to_integer(stdio::decimal_length(value as uint64)) <= 2147483647;
    owns buf[0..len as uint64];
    ensures result == stdio::decimal_length(value as uint64) as int32;
} by {
    have 0 <= len and len <= 2147483647 by close();
    have to_integer(len as uint64) == to_integer(len) by {
        deduce(0 <= to_integer(len), to_integer(len) <= 2147483647);
    }
    have len as uint64 != 0u64;
    step(snprintf);
}
```

```expect
pass
```
