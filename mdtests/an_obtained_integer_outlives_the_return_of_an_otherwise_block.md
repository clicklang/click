# An `Integer` obtained in `otherwise` is still in scope after the `return`

The mathematical `Integer` case of
[`an_obtained_nat_outlives_the_return_of_an_otherwise_block.md`](an_obtained_nat_outlives_the_return_of_an_otherwise_block.md).

```c filename=otherwise_integer.c
int count(int n) {
    int i = 0;
    while (i < n) { i = i + 1; }
    return 0;
}
```

```click
verifying "otherwise_integer.c";
import click::nat;
function depth(n: Nat) -> Integer decreases n {
    match n { Nat::Zero => 0, Nat::Succ(m) => 1 + depth(m) }
}
int32 count(int32 n) {
    let k: uint64;
    requires 0 <= n;
    requires exists (t: Integer) { t == to_integer(k) };
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
        otherwise {
            finish();
            let t = obtain(exists (t: Integer) { t == to_integer(k) });
            have t == to_integer(k) by { close(); }
            step();
            have t == to_integer(k) by { close(); }
            close();
        }
    }
}
```

```expect
pass
```
