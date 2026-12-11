# A theorem's `let` is an opaque value in its proof

Inside a theorem's proof, each contract `let` names a fresh value, and the
proof starts from its defining fact, `shorter == to_integer(n) - 4`, after
the theorem's `requires`. A `have` that names `shorter` reads that value, and
`close()` uses the definition like any other fact. `deduce(...)` reads only
the premises it lists, so it cites the definition
(`mdtests/a_theorem_let_definition_is_cited_by_deduce.md` shows the refusal
without it). The goal the proof closes names the value too: it is
`0 <= shorter`. The theorem's statement is unchanged: the kernel discharges
the definition from the checked proof, and an application reads the `let`
through a `let` binding, so it never sees the proof's values.

A typed narrow `let` names its native value, so its definition is the
conversion the `let` performs, `r == (a * b) as int16`.

```click
theorem shifted(n: int32) {
    let shorter: Integer = to_integer(n) - 4;
    requires 4 <= n;
    ensures 0 <= shorter by {
        have shorter == to_integer(n) - 4 by close();
        have 0 <= shorter by {
            deduce(shorter == to_integer(n) - 4, 4 <= to_integer(n));
        }
        close();
    }
}

theorem narrow_product(a: int16, b: int16) {
    requires 0 <= to_integer(a) * to_integer(b);
    requires to_integer(a) * to_integer(b) <= 32767;
    let r: int16 = a * b;
    ensures to_integer(r) == to_integer(a) * to_integer(b) by {
        deduce(r == (a * b) as int16, 0 <= to_integer(a) * to_integer(b), to_integer(a) * to_integer(b) <= 32767);
    }
}

theorem uses_shifted(m: int32) {
    requires 10 <= m;
    ensures 0 <= to_integer(m) - 4 by {
        apply(shifted(m));
    }
}
```

```expect
pass
```
