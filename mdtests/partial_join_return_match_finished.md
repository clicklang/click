# A continuing sibling cannot reach the continuation of a nested match

```c filename=nested_return_scopes.c
int pick_match(int *p, int z) { return 5; }
```

```click
verifying "nested_return_scopes.c";

spec enum Tag { First, Second }
resource slot(p: int32*) {
    field model: Tag;
    owns p[0..1];
}

int32 pick_match(int32* p, int32 z) {
    owns r: slot(p);
    ensures result == 5;
} by {
    step();
    if z == 0 {
        with(r) {
            match r.model {
                Tag::First => { finish(); close(); },
                Tag::Second => { finish(); close(); },
            }
            have false;
        }
    } else {}
    close();
}
```

```expect
fail: no `match` arm reaches the continuation
```
