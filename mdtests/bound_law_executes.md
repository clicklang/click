# An execution theorem uses a law its instance has already proved

`proof` precedes `is_five`, so the law is available there.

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
theorem proof() { ensures 1 == 1; }
theorem is_five() executes five(int32 x) {
    ensures Five(&five) by {
        apply(helper<int32>());
        step(five);
        close();
    }
}
instance Reflexive<int32> { law same = proof; }
```

```expect
pass
```
