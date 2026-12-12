# Logical arms share facts inside a resource scope after return

Each split contributes a checked fact to the remainder of the scope.

```c filename=post_return_scoped_joins.c
int test(int *p, int *q, int flag) {
    return 2;
}
```

```click
verifying "post_return_scoped_joins.c";

spec enum Choice { First, Second }
resource slot(p: int32*) {
    field model: int32;
    owns p[0..1];
}
resource choice(q: int32*) {
    field model: Choice;
    owns q[0..1];
}

predicate from_if() { true }
predicate from_cases() { true }
predicate from_match() { true }

int32 test(int32* p, int32* q, int32 flag) {
    requires flag == 0 or flag == 1;
    owns r: slot(p);
    owns c: choice(q);
    ensures result == 2;
} by {
    step();
    with(r) {
        if flag == 0 {
            have from_if() by { reveal(from_if()); close(); }
        } else {
            have from_if() by { reveal(from_if()); close(); }
        }
        have from_if() by close();
        cases {
            flag == 0 => { have from_cases() by { reveal(from_cases()); close(); } }
            flag == 1 => { have from_cases() by { reveal(from_cases()); close(); } }
        }
        have from_cases() by close();
        match c.model {
            Choice::First => { have from_match() by { reveal(from_match()); close(); } }
            Choice::Second => { have from_match() by { reveal(from_match()); close(); } }
        }
        have from_match() by close();
    }
    close();
}
```

```expect
pass
```
