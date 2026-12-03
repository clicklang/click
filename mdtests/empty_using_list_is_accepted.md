# Deduction accepts zero premises

A goal that holds on its own can be proved with `deduce()`.

```click
theorem reflexive(x: int32) {
    ensures x == x by close();
}

theorem empty_using_lists(x: int32, k: int32) {
    requires forall (j: int32) { j + 0 == j };
    ensures x == x by { deduce(); }
    ensures (x & 255) <= 255 by { deduce(); }
    ensures x + 0 == x + 0 by { deduce(); }
    ensures x == x by { apply(reflexive(x)); }
    ensures k + 0 == k by {
        instantiate(forall (j: int32) { j + 0 == j }, k);
        close();
    }
}
```

```expect
pass
```
