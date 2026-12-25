# An execution theorem cannot use a law before its instance proves it

`is_five` is checked before `proof`, so the instance has no proved law yet.
The rule is the one a pure theorem follows (`bound_law_cycle`).

```c filename=law.c
int five(int x) { return 5; }
```

```click
verifying "law.c";

contract int32 Five(int32 x) { ensures result == 5; }
int32 five(int32 x) { ensures result == 5; }

bound Reflexive<T> { law same() { ensures 1 == 1; } }
theorem helper<T: Reflexive>() {
    ensures 1 == 1 by {
        apply(Reflexive::same<T>());
        close();
    }
}
theorem is_five() executes five(int32 x) {
    ensures Five(&five) by {
        apply(helper<int32>());
        step(five);
        close();
    }
}
theorem proof() { ensures 1 == 1; }
instance Reflexive<int32> { law same = proof; }
```

```expect
fail: unavailable until its laws are proved
```
