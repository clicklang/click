# `deduce` uses a listed premise that names an obtained `Nat`

The arithmetic applies a library theorem whose premise is the listed one, so
that premise is read with the names the proof has obtained.

```c filename=deduce_obtained.c
int zero(int *p) { *p = 1; return 0; }
```

```click
verifying "deduce_obtained.c";
import click::nat;
function depth(n: Nat) -> Integer decreases n { match n { Nat::Zero => 0, Nat::Succ(m) => 1 + depth(m) } }
int32 zero(int32* p) {
    let k: uint64;
    owns p[0..1];
    requires exists (t: Nat) { 0 <= to_integer(k) - depth(t) };
    ensures result == 0;
} by {
    let t = obtain(exists (t: Nat) { 0 <= to_integer(k) - depth(t) });
    have depth(t) <= to_integer(k) by { deduce(0 <= to_integer(k) - depth(t)); }
    step();
    step();
    close();
}
```

```expect
pass
```
