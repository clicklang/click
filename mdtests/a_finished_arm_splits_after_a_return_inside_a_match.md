# A finished arm may split after a `return` inside a `match`

A `match` arm of a finished arm returns and then splits its outcome. The
expansion keeps that split in the written `match` arm, beside arms that
return once and an arm a contradiction closes.

```c filename=arm.c
int by_match(int n) {
    if (n > 0) { return 1; }
    return 0;
}
int four_arms(int n) { if (n > 0) { return 1; } return 0; }
```

```click
verifying "arm.c";
import click::nat;
function depth(n: Nat) -> Integer decreases n {
    match n { Nat::Zero => 0, Nat::Succ(m) => 1 + depth(m) }
}
spec enum Tri { A, B, C, D }
function code(t: Tri) -> Integer { match t { Tri::A => 0, Tri::B => 1, Tri::C => 2, Tri::D => 3 } }

int32 by_match(int32 n) {
    let k: uint64;
    requires exists (t: Nat) { depth(t) == to_integer(k) };
    ensures result == 0 or result == 1;
} by {
    let t = obtain(exists (t: Nat) { depth(t) == to_integer(k) });
    branch {
        true => {
            match t {
                Nat::Zero => { step(); finish(); },
                Nat::Succ(m) => {
                    step();
                    if n < 5 { finish(); } else { have n > 4 by { close(); } finish(); }
                }
            }
        }
        false => {}
    }
    step();
    close();
}

int32 four_arms(int32 n) {
    let k: uint64;
    requires exists (t: Tri) { code(t) == to_integer(k) };
    requires k != 1;
    ensures result == 0 or result == 1;
} by {
    let t = obtain(exists (t: Tri) { code(t) == to_integer(k) });
    branch {
        true => {
            match t {
                Tri::A => { step(); finish(); },
                Tri::B => { have code(t) == 1 by { close(); } have to_integer(k) == 1 by { close(); } have k == 1 by { close(); } close(); },
                Tri::C => { step(); if n < 6 { have n < 7 by { close(); } finish(); } else { finish(); } },
                Tri::D => { step(); finish(); }
            }
        }
        false => {}
    }
    step();
    close();
}
```

```expect
pass
```
