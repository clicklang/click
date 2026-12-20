# A live arm can prove the join fact in a local `have`

```c filename=sample.c
int identity(int n) { return n; }
```

```click
verifying "sample.c";

int32 identity(int32 n) {
    ensures result == n;
} by {
    if n == 0 ensuring { fact exists (i: int32) { i == n }; } then {
        witness(n);
    } else {
        witness(n);
    }
    let w = obtain(exists (i: int32) { i == n });
    have w == n;
    step();
}
```

```expect
fail: To prove a fact here, write `have P by { ... }`
```
