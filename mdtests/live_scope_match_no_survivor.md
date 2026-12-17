# A nested match rejects a continuation after every constructor returned

```c filename=partial_match.c
int count_down(int n, int *p) {
    return 0;
}
```

```click
verifying "partial_match.c";

spec enum Choice { First, Second, Third }
resource choice(p: int32*) {
    field model: Choice;
    owns p[0..1];
}

int32 count_down(int32 n, int32* p) {
    requires n >= 0;
    owns c: choice(p);
    ensures result == 0;
} by {
    if n == 0 {
        match c.model {
            Choice::First => { step(); close(); },
            Choice::Second => { step(); close(); },
            Choice::Third => { step(); close(); },
        }
        have false;
    } else {
        finish();
        step();
        close();
    }
}
```

```expect
fail: no `match` arm reaches the continuation
```
