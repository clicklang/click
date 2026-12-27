# A `Nat` obtained in `otherwise` is still in scope after the `return`

The tactics after the `return` run in the scope they are written in, which
holds the obtained name whatever its sort.

```c filename=otherwise_obtained.c
int count(int n) {
    int i = 0;
    while (i < n) { i = i + 1; }
    return 0;
}
```

```click
verifying "otherwise_obtained.c";
import click::nat;
function depth(n: Nat) -> Integer decreases n {
    match n { Nat::Zero => 0, Nat::Succ(m) => 1 + depth(m) }
}
int32 count(int32 n) {
    let k: uint64;
    requires 0 <= n;
    requires exists (t: Nat) { depth(t) == to_integer(k) };
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
        otherwise {
            finish();
            let t = obtain(exists (t: Nat) { depth(t) == to_integer(k) });
            have depth(t) == to_integer(k) by { close(); }
            step();
            have depth(t) == to_integer(k) by { close(); }
            close();
        }
    }
}
```

```expect
pass
```
