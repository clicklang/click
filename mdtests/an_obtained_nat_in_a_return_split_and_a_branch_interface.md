# An obtained `Nat` is in scope in every proof position of its block

A split and a `match` after the `return`, a `match` before it, and a
`branch ensuring` fact each name a `Nat` the block obtained earlier.

```c filename=obtained_positions.c
int split_after(int n) {
    if (n) { return 0; }
    n = 0;
    return n;
}

int match_after(int n) {
    if (n) { return 0; }
    n = 0;
    return n;
}

int match_before(int n) {
    if (n) { return 0; }
    n = 0;
    return n;
}

int join(int n) {
    if (n) { n = 0; } else { n = 1; }
    return 0;
}
```

```click
verifying "obtained_positions.c";
import click::nat;
function depth(n: Nat) -> Integer decreases n {
    match n { Nat::Zero => 0, Nat::Succ(m) => 1 + depth(m) }
}

int32 split_after(int32 n) {
    let k: uint64;
    requires exists (t: Nat) { depth(t) == to_integer(k) };
    ensures result == 0;
} by {
    branch {
        true => {
            finish();
            let t = obtain(exists (t: Nat) { depth(t) == to_integer(k) });
            step();
            if depth(t) == 0 {
                have to_integer(k) == 0 by { close(); }
                finish();
            } else {
                have not to_integer(k) == 0 by { close(); }
                finish();
            }
        }
        false => {}
    }
    step();
    step();
}

int32 match_after(int32 n) {
    let k: uint64;
    requires exists (t: Nat) { depth(t) == to_integer(k) };
    ensures result == 0;
} by {
    branch {
        true => {
            finish();
            let t = obtain(exists (t: Nat) { depth(t) == to_integer(k) });
            step();
            match t {
                Nat::Zero => { have depth(t) == to_integer(k) by { close(); } finish(); },
                Nat::Succ(m) => { have depth(t) == to_integer(k) by { close(); } finish(); }
            }
        }
        false => {}
    }
    step();
    step();
}

int32 match_before(int32 n) {
    let k: uint64;
    requires exists (t: Nat) { depth(t) == to_integer(k) };
    ensures result == 0;
} by {
    branch {
        true => {
            finish();
            let t = obtain(exists (t: Nat) { depth(t) == to_integer(k) });
            match t {
                Nat::Zero => { step(); have depth(t) == to_integer(k) by { close(); } close(); },
                Nat::Succ(m) => { step(); have depth(t) == to_integer(k) by { close(); } close(); }
            }
        }
        false => {}
    }
    step();
    step();
}

int32 join(int32 n) {
    let k: uint64;
    requires exists (t: Nat) { depth(t) == to_integer(k) };
    ensures result == 0;
} by {
    let t = obtain(exists (t: Nat) { depth(t) == to_integer(k) });
    branch ensuring { fact depth(t) == to_integer(k); } {
        true => { step(); }
        false => { step(); }
    }
    step();
    have depth(t) == to_integer(k) by { close(); }
}
```

```expect
pass
```
