# A pointer minus an unsigned count steps back by its value

C moves `p - i` back by the value of `i` whatever its type. Every place a
contract writes the step reads it so: a result, a read, an owned range, a
memory range, a pointer difference and a function body.

```c filename=step.c
int *back(int *p, unsigned int i) { return p - i; }
int *back_long(int *p, unsigned long i) { return p - i; }
int read_back(int *p, unsigned int i) { return *(p - (i + 1u)); }
int read_owned(int *p, unsigned long i) { return *(p - i); }
```

```click
verifying "step.c";
int32* back(int32* p, uint32 i) {
    requires i == 1u32;
    owns p[-1..1];
    ensures result == p - i;
    ensures result == p - 1;
}
int32* back_long(int32* p, uint64 i) {
    requires i == 1u64;
    owns p[-1..1];
    ensures result == p - i;
    ensures result == p - 1;
}
int32 read_back(int32* p, uint32 i) {
    requires i == 1u32;
    owns p[-2..1];
    ensures result == *(p - (i + 1u32));
}
int32 read_owned(int32* p, uint64 i) {
    requires i == 1u64;
    owns (p - i)[0..1];
    ensures result == p[-1];
}
theorem steps(p: int32*, a: uint8, b: uint32, c: uint64) {
    requires a == 1 as uint8;
    requires b == 1u32;
    requires c == 1u64;
    ensures p - a == p - 1;
    ensures p - b == p - 1;
    ensures p - c == p - 1;
    ensures p - 1u32 == p - 1;
    ensures p - (p - b) == 1i64;
    ensures separate(memory((p - b)[0..1]), memory(p[0..1]));
}
theorem written_negation_still_wraps(p: int32*, i: uint32) {
    requires i == 1u32;
    ensures p + (0u32 - i) == p + 4294967295u32;
}
```

```expect
pass
```
