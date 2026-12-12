# a decreases measure reads an Integer let by name

A function's `decreases` measure reads the contract `let`s it names as
bindings, like every other contract expression. An Integer `let` is a
binding until Integer lowering, so pasting the machine `let`s into the
measure left it unbound.

```c filename=a_decreases_measure_reads_an_integer_let.c
int32 countdown(int32 n) {
    if (n > 0) return countdown(n - 1);
    return 0;
}
```

```click
verifying "a_decreases_measure_reads_an_integer_let.c";

int32 countdown(int32 n) {
    let m: Integer = to_integer(n);
    decreases m;
    requires n >= 0;
    ensures result == 0;
}
```

```expect
pass
```
