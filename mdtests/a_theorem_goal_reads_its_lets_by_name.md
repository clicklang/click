# A theorem's goal reads its `let`s by name

Inside a theorem's proof, the goal names each contract `let` as the opaque
value the proof gives it, so `ensures left_first` is the goal `left_first`
and `ensures 0 <= shorter` is the goal `0 <= shorter`. A `rewrite` with the
`let`'s defining fact replaces the name by its value, and a later `let`'s
definition reads an earlier one by its name, so `check_node` is rewritten
after `left_first` is. An application of the theorem reads the `let`s
expanded (`mdtests/a_theorem_let_is_an_opaque_value_in_its_proof.md`).

```click
theorem node_checked_first(node: uint64, target: uint64, left: Bool, right: Bool) {
    let check_node: Bool = if node == target { true } else { right };
    let left_first: Bool = if left { true } else { check_node };
    requires node == target;
    ensures left_first by {
        have check_node == true by close();
        rewrite(left_first, if left { true } else { check_node });
        rewrite(check_node, true);
        if left {
            close();
        } else {
            close();
        }
    }
}

theorem shorter_is_nonnegative(n: int32) {
    let shorter: Integer = to_integer(n) - 4;
    requires 4 <= n;
    ensures 0 <= shorter by {
        rewrite(shorter, to_integer(n) - 4);
        close();
    }
}

theorem applies_shorter(m: int32) {
    requires 9 <= m;
    ensures 0 <= to_integer(m) - 4 by {
        apply(shorter_is_nonnegative(m));
    }
}
```

```expect
pass
```
