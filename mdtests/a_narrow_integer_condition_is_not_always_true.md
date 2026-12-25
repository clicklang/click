# A narrow condition of unknown value does not choose a branch

```c filename=narrow.c
int branch(signed char v) { if (v) { return 5; } return 6; }
```

```click
verifying "narrow.c";
int32 branch(int8 v) { ensures result == 5; }
```

```expect
fail: left side evaluated to 6, right side evaluated to 5
```
