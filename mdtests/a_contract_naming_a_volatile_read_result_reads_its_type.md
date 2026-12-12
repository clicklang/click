# A contract naming a volatile read's result reads the pointer it loaded

A contract is elaborated before the body runs, so the type of
`statement(0).read_event(0).result` comes from the program: the volatile
load of `*cell`, a `int32 *`.

```c filename=volatile_read_result.c
int32 *f(int32 * volatile *cell) {
    int32 *saved = *cell;
    return saved;
}
```

```click
verifying "volatile_read_result.c";

int32 *f(int32 **cell) {
    views *cell;
    ensures result == statement(0).read_event(0).result;
}
```

```expect
pass
```
