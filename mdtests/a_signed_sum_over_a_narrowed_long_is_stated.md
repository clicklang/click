# A signed sum over a narrowed `long` is stated as signed

`1 + (int)*p * 1000` requires the addition to be representable, and that
requirement names the product. The kernel's low-word cast records no sign, so
its default spelling is `as uint32`, which would make the whole product
unsigned. Signed 32-bit arithmetic spells such an operand `as int32`.

```c filename=narrowed.c
int scaled(int a, long *p) { return 1 + (int)*p * 1000; }
int nested(int a, long *p) { return 1 + (2 + (3 + (int)*p) * 2) * 2; }
int unsigned_word(int a, long *p) { return 5 + (int)((unsigned)*p * 2u); }
```

```click
verifying "narrowed.c";

int32 scaled(int32 a, int64* p) {
    views p[0..1];
    requires a == 3;
    requires p[0] == ((a * 3) as int64);
    ensures result == 9001;
}

int32 nested(int32 a, int64* p) {
    views p[0..1];
    requires a == 3;
    requires p[0] == ((a * 3) as int64);
    ensures result == 53;
}

int32 unsigned_word(int32 a, int64* p) {
    views p[0..1];
    requires a == 3;
    requires p[0] == ((a * 3) as int64);
    ensures result == 23;
}
```

```expect
pass
```
