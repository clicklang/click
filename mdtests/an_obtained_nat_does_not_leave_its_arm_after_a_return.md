# An obtained `Nat` does not reach a sibling arm after the `return`

Only the first arm obtains `t`. The second arm's tactics after its own
`return` do not see it.

```c filename=obtained_sibling.c
int pick(int n) {
    if (n) { return 0; }
    n = 0;
    return n;
}
```

```click
verifying "obtained_sibling.c";
import click::nat;
function depth(n: Nat) -> Integer decreases n {
    match n { Nat::Zero => 0, Nat::Succ(m) => 1 + depth(m) }
}
int32 pick(int32 n) {
    let k: uint64;
    requires exists (t: Nat) { depth(t) == to_integer(k) };
    ensures result == 0;
} by {
    branch {
        true => {
            finish();
            if n > 5 {
                let t = obtain(exists (t: Nat) { depth(t) == to_integer(k) });
                step();
                close();
            } else {
                step();
                have depth(t) == to_integer(k) by { close(); }
                close();
            }
        }
        false => {}
    }
    step();
    step();
}
```

```expect
fail: `t` is not an algebraic binding in this scope
```
