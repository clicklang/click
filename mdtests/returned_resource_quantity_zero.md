# A zero quantity has no facts

A helper can take and return zero copies without establishing any of the
body's facts, even when the body contains no memory.

```c filename=transfer.c
void pass(int n) { }
void use(void) { pass(5); }
```

```click
verifying "transfer.c";
resource three(n: int32) { fact n == 3; }

void pass(int32 n) {
    owns 0 of three(n);
}
void use() {
    ensures 5 == 3;
}
```

```expect
fail: `ensures 5 == 3` failed
```
