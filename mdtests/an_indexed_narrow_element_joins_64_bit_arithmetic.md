# An indexed narrow element joins 64-bit arithmetic

The load of `p[i]` is registered only when something consumes it, and widening
the element to 64 bits does. That conversion may be a cast, one of C's usual
conversions, or a cast around more arithmetic. All but `implicit` once stopped
the verifier with a panic, and `implicit` was refused with a type mismatch. No
premise may mention `p[i]`, since that would register the read first.

```c filename=indexed_widening.c
void cast(unsigned short *p, unsigned long k, int i) {
    p[3] = (unsigned long)p[i] + k;
}
void implicit(unsigned short *p, unsigned long k, int i) {
    p[3] = p[i] + k;
}
void nested(short *p, unsigned long k, int i) {
    p[3] = (unsigned long)(p[i] ^ 1) + k;
}
void two_reads(int *p, int i, int j) {
    p[3] = (unsigned long)p[i] & (unsigned long)p[j];
}
void signed_word(short *p, long k, int i) {
    p[3] = (long)p[i] & k;
}
```

```click
verifying "indexed_widening.c";

void cast(uint16* p, uint64 k, int32 i) {
    owns p[0..4];
    requires 0 <= i and i < 3;
    ensures p[3] == (((old(p[i]) as uint64) + k) as uint16);
}

void implicit(uint16* p, uint64 k, int32 i) {
    owns p[0..4];
    requires 0 <= i and i < 3;
    ensures p[3] == (((old(p[i]) as uint64) + k) as uint16);
}

void nested(int16* p, uint64 k, int32 i) {
    owns p[0..4];
    requires 0 <= i and i < 3;
    ensures p[3] == (((((old(p[i]) as int32) ^ 1) as uint64) + k) as int16);
}

void two_reads(int32* p, int32 i, int32 j) {
    owns p[0..4];
    requires 0 <= i and i < 3;
    requires 0 <= j and j < 3;
    ensures p[3] == (((old(p[i]) as uint64) & (old(p[j]) as uint64)) as int32);
}

void signed_word(int16* p, int64 k, int32 i) {
    owns p[0..4];
    requires 0 <= i and i < 3;
    ensures p[3] == (((old(p[i]) as int64) & k) as int16);
}
```

```expect
pass
```
