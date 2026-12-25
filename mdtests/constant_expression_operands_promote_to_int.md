# Constant expression operands promote to `int`

Each operand narrower than `int` promotes to `int` before arithmetic,
complement, or comparison (C11 6.3.1.1p2), in a constant expression as in any
other. The sum of two `unsigned char` constants is not reduced modulo 256.

```c filename=constants.c
enum { SUM = (unsigned char)200 + (unsigned char)100 };
static const int complement = ~(unsigned char)0;
static const int ordered = (signed char)-1 < (unsigned char)1;

int sum(void) { return SUM; }
int all_ones(void) { return complement; }
int is_ordered(void) { return ordered; }
int selected(int x) {
    switch (x) {
    case (unsigned char)200 + (unsigned char)100: return 1;
    default: return 0;
    }
}
int halved(void) {
    signed char c = (((unsigned char)0 - (unsigned char)1) >> 1) + 1;
    return c;
}
```

```click
verifying "constants.c";

int32 sum() { ensures result == 300; }
int32 all_ones() { ensures result == -1; }
int32 is_ordered() { ensures result == 1; }
int32 selected(int32 x) { requires x == 300; ensures result == 1; }
int32 halved() { ensures result == 0; }
```

```expect
pass
```
