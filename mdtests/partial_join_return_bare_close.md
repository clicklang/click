# Closing a refuted arm after return leaves its siblings open

The contradiction is proved on the returned state. No arm needs to
change resources or declare an interface to keep the continuation.

```c filename=return_close.c
int by_if(int x, int y) { return x; }
int by_cases(int x) { return x; }
int by_match(int x) { return x; }
```

```click
verifying "return_close.c";

spec enum Tag { A, B, C }
resource tag() { field model: Tag; }

int32 by_if(int32 x, int32 y) {
    requires x > 0;
    requires y > 0;
    ensures result == x;
} by {
    step();
    if x <= 0 or y <= 0 {
        have false by close();
        close();
    } else {}
    have result == x;
    close();
}

int32 by_cases(int32 x) {
    owns r: tag();
    owns n: tag();
    requires r.model == n.model;
    requires n.model != Tag::A;
    ensures result == x;
} by {
    step();
    cases {
        r.model != Tag::A => {}
        r.model == Tag::A => {
            have false by close();
            close();
        }
    }
    have r.model != Tag::A;
    close();
}

int32 by_match(int32 x) {
    owns r: tag();
    owns n: tag();
    requires r.model == n.model;
    requires n.model != Tag::A;
    ensures result == x;
} by {
    step();
    match r.model {
        Tag::A => {
            if x == 1 {
                have false by close();
                close();
            } else {
                have false by close();
                close();
            }
        },
        Tag::B => { have r.model != Tag::A; },
        Tag::C => { have r.model != Tag::A; },
    }
    have r.model != Tag::A;
    close();
}
```

```expect
pass
```
