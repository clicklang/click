# A unit a call produced is not spent under another name

In the second arm `a != b`, so no unit of `b` is held.

```c filename=t.c
void gain(int c);
void spend(int c);
int f(int a, int b) {
    gain(a);
    if (a == b) {
        spend(b);
    } else {
        spend(b);
    }
    return 0;
}
```

```click
verifying "t.c";

abstract resource unit(p: int32);

extern void gain(int32 c) { produces 2 of unit(c); }
extern void spend(int32 c) { consumes unit(c); }

int32 f(int32 a, int32 b) {
    ensures 0 == 0;
}
```

```expect
fail: missing resource fact `owns unit(b)`
```
