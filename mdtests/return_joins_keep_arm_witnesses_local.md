# Returned logical arms keep common facts and scope their witnesses

```c filename=return_join_witnesses.c
int check(int x, int flag) { return x; }
```

```click
verifying "return_join_witnesses.c";

spec enum Choice { First, Second }
resource choice() { field model: Choice; }

predicate joined_if() { true }
predicate joined_cases() { true }
predicate joined_match() { true }

int check(int x, int flag) {
    requires exists (value: int32) { value == x };
    requires flag == 0 or flag == 1;
    owns c: choice();
    ensures joined_if();
    ensures joined_cases();
    ensures joined_match();
} by {
    step();
    if flag == 0 {
        let k = obtain(exists (value: int32) { value == x });
        have k == x by close();
        have joined_if() by { reveal(joined_if()); close(); }
    } else {
        have joined_if() by { reveal(joined_if()); close(); }
    }
    cases {
        flag == 0 => { have joined_cases() by { reveal(joined_cases()); close(); } }
        flag == 1 => {
            let k = obtain(exists (value: int32) { value == x });
            have k == x by close();
            have joined_cases() by { reveal(joined_cases()); close(); }
        }
    }
    match c.model {
        Choice::First => {
            let k = obtain(exists (value: int32) { value == x });
            have k == x by close();
            have joined_match() by { reveal(joined_match()); close(); }
        }
        Choice::Second => { have joined_match() by { reveal(joined_match()); close(); } }
    }
    let k = obtain(exists (value: int32) { value == x });
    have k == x by close();
    close();
    close();
    close();
}
```

```expect
pass
```
