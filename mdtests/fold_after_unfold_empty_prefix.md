# An empty prefix leaves the cell at its start available for folding

The old endpoint is provably zero. The new endpoint is symbolically one, so the fold needs the owner supplied by the caller at the same start.

```c filename=fill.c
void fill(int *data, int n) {}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "fill.c";

resource prefix(data: int32*) {
    field n: int32;
    owns data[0..n];
}

void fill(int32* data, int32 n) {
    owns s: prefix(data);
    consumes *data;
    requires s.n == 0;
    requires n == 1;
    ensures s.n == 1;
} by {
    let { n: previous } = unfold(s);
    let s = fold(prefix(data), { n: n });
    step_until(function.exit);
    close();
}
```

```expect
pass
```
