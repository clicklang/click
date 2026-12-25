# A requirement is stated after the ones it needs

`(c - 1L) / 2` has two requirements: `c - 1L` does not overflow, and the
quotient is representable. Stating the second one names `c - 1L`, which has a
value only once the first is proved. The implicit step proves them in order and
states each one where the earlier ones are facts. For an operand of type `int`
or wider the range was found without the earlier fact; an 8- or 16-bit operand
needs it.

```c filename=halves.c
long half_byte(unsigned char c) { return (c - 1L) / 2; }
long half_signed(signed char c, long b) { return (c + b) / 2; }
long half_short(unsigned short c, long d) { return (c * 3L) / d; }
```

```click
verifying "halves.c";

int64 half_byte(uint8 c) {
    requires c == 9u8;
    ensures result == 4;
}

int64 half_signed(int8 c, int64 b) {
    requires b >= 0;
    requires b <= 100;
    ensures true;
}

int64 half_short(uint16 c, int64 d) {
    requires d == 2;
    ensures true;
}
```

```expect
pass
```
