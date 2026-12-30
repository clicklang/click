# A widened resource argument keeps its value

Widening `i` to `int64` keeps its sign: `slot(-1)` is not
`slot(4294967295)`, which a conversion through the 32-bit pattern would make it.

```c filename=t.c
int f(int i) { return 0; }
```

```click
verifying "t.c";
abstract resource slot(k: int64);
int32 f(int32 i) {
    requires i == -1;
    consumes slot(i);
    produces slot(4294967295);
}
```

```expect
fail: owns slot(4294967295
```
