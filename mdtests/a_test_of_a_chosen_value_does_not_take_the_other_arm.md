# A test of a chosen value does not take the other arm

The outer choice is 1, not 2.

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
    ensures result == 2;
}
```

```expect
fail: `ensures result == 2` failed
```
