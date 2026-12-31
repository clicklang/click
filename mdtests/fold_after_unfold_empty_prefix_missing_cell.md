# An empty prefix cannot supply the cell at its start

Without the caller's cell, changing the endpoint from zero to one would create ownership.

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
fail: fold requires ownership of the complete instance body
```
