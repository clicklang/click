# Proof splits after return keep facts established by every live arm

An empty interface requests the join. An exact `apply` in the continuation
uses the implication every arm established.

```c filename=return_joins_keep_common_facts.c
int by_if(int x) { return x; }
int by_cases(int x) { return x; }
int by_match(int *p) { return *p; }
```

```click
verifying "return_joins_keep_common_facts.c";

spec enum Tag { First, Second, Other(int) }

resource cell(p: int*) {
    field model: Tag;
    owns p[0..1];
}

int by_if(int x) {
    ensures result == x;
} by {
    step_until(function.exit);
    if result <= 0 ensuring {} then {
        have true implies result == x;
    } else {
        have true implies result == x;
    }
    apply(true implies result == x);
    if result <= 5 {
        finish();
        close();
    } else {
        finish();
        close();
    }
}

int by_cases(int x) {
    requires x == 1 or x == 2 or x == 3;
    ensures result == x;
} by {
    step_until(function.exit);
    cases ensuring {} {
        x == 1 => { have true implies result == x; }
        x == 2 => { have true implies result == x; }
        x == 3 => { have true implies result == x; }
    }
    apply(true implies result == x);
    close();
}

int by_match(int *p) {
    owns c: cell(p);
    ensures result == p[0];
} by {
    step_until(function.exit);
    match old(c.model) ensuring { owns c: cell(p); } {
        Tag::First => { have true implies result == p[0]; }
        Tag::Second => { have true implies result == p[0]; }
        Tag::Other(value) => { have true implies result == p[0]; }
    }
    apply(true implies result == p[0]);
    close();
}
```

```expect
pass
```
