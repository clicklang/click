# An obtained `Nat` after a `return` has only the facts it was obtained with

The name is in scope after the `return`, and a claim about it is still
checked.

```c filename=obtained_false.c
int pick(int n) {
    if (n) { return 0; }
    n = 0;
    return n;
}
```

```click
verifying "obtained_false.c";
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
            let t = obtain(exists (t: Nat) { depth(t) == to_integer(k) });
            step();
            have depth(t) == to_integer(k) + 1 by { close(); }
            close();
        }
        false => {}
    }
    step();
    step();
}
```

```expect
fail: could not establish `depth(t) == (to_integer(k) + 1)`
```
