# A return match can read a witness obtained by the preceding proof

The guard reads the outcome proof's witness, so the match is reached when the
return proof evaluates that guard. Its live arm binds the same witness.

```c filename=match_after_deferred_guard.c
int32 read(int32 n) { return n; }
```

```click
verifying "match_after_deferred_guard.c";

spec enum Model { Here(int32), Missing }

int32 read(int32 n) {
    requires (0..n).any(|i| { i != 1 });
    ensures exists (k: int32) { k < result };
} by {
    step_until(function.exit);
    let k = obtain((0..n).any(|i| { i != 1 }));
    if k < n {
        match Model::Here(k) {
            Model::Missing => {},
            Model::Here(value) => {
                have value == k by close();
                finish();
                witness(k);
                close();
            },
        }
    } else {
        have false by close();
    }
}
```

```expect
pass
```
