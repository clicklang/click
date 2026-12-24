# An 8- or 16-bit condition is tested at its own width

C compares a condition with zero after promotion, which is the same test at
the operand's own width. Debug builds of the verifier check that a fact about
an 8- or 16-bit variable is not stated at 32 bits.

```c filename=narrow.c
int branch(signed char v) { if (v) { return 5; } return 6; }
int choose(unsigned char v) { return v ? 5 : 6; }
int both(short v) { return v && 1; }
int negate(unsigned short v) { return !v; }
int constant(void) { signed char v = 1; return v ? 5 : 6; }
int converted(void) { unsigned char v = 300; int n = 0; if (v && v < 50) n = v; return n; }
int wrapped(void) { unsigned char a[2] = {300, 256}; return (a[0] ? 1 : 2) + (a[1] ? 10 : 20); }
```

```click
verifying "narrow.c";
int32 branch(int8 v) { requires v == -1; ensures result == 5; }
int32 choose(uint8 v) { requires v == 0; ensures result == 6; }
int32 both(int16 v) { requires v == 256; ensures result == 1; }
int32 negate(uint16 v) { requires v == 65535; ensures result == 0; }
int32 constant() { ensures result == 5; }
int32 converted() { ensures result == 44; }
int32 wrapped() { ensures result == 21; }
```

```expect
pass
```
