# Units two calls produced are spent one at a time

Each `gain` gives back two units of the same resource. One `spend` takes one of the
four, and the caller returns the other three.

```c filename=t.c
void gain(int c);
void spend(int c);
int f(int a) {
    gain(a);
    gain(a);
    spend(a);
    return 0;
}
```

```click
verifying "t.c";

abstract resource unit(p: int32);

extern void gain(int32 c) { produces 2 of unit(c); }
extern void spend(int32 c) { consumes unit(c); }

int32 f(int32 a) {
    produces 3 of unit(a);
    ensures 0 == 0;
}
```

```expect
pass
```
