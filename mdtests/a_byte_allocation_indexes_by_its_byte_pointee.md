# A byte allocation indexes by its byte pointee

`statement(0).allocation` names the `uint8 *` that `malloc` returned, so
`allocation[1]` is the byte at offset 1. Click once typed an allocation
term as an `int32` pointer when stepping it, so it read `allocation[1]` as
the `int32` cell at offset 4 and `close()` did not find this fact.

```c filename=byte_allocation.c
void f() {
    uint8* b = malloc(2);
    if (b == 0) { return; }
    b[1] = 9;
    free(b);
}
```

```click
verifying "byte_allocation.c";
void f() { ensures true; } by {
    step_until(statement(1).entry);
    branch { true => { step(); } false => {} }
    step();
    have statement(0).allocation[1] == 9u8 by { close(); }
    step_until(function.exit);
}
```

```expect
pass
```
