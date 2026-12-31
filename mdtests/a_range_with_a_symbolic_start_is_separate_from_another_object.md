# A range with a symbolic start is separate from another object

`i` is known to lie in both arrays, so each range stays in its own array.

```c filename=t.c
int f(int i) {
    int a[10];
    int b[10];
    a[0] = 1;
    b[0] = 1;
    return 0;
}
```

```click
verifying "t.c";
int32 f(int32 i) {
    requires 0 <= i;
    requires i < 10;
    ensures result == 0;
} by {
    step();
    step();
    step();
    step();
    have separate(memory(a[i..10]), memory(b[0..i])) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
