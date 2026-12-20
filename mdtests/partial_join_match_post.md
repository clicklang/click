# A nested finish inside a constructor after return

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
    step();
    close();
    match c.model {
        Choice::First => {},
        Choice::Second => {
            if n == 1 { finish(); close(); } else {}
        },
        Choice::Third => {},
    }
    have n >= 0;
    close();
}
```

```expect
pass
```
