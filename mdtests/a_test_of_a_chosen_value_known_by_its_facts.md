# A test of a chosen value known by its facts

`b` is nonzero, so the inner choice is `b` and the outer one is 1.

```c filename=t.c
int f(short a, unsigned int b) {
    b *= (b == b);
    b = (b ? b : a) ? 1 : 2;
    return b;
}
```

```click
verifying "t.c";
int32 f(int16 a, uint32 b) {
    requires a == 3;
    requires b == 3177105842;
    ensures result == 1;
}
```

```expect
pass
```
