# A finishing arm inside a nested returned scope leaves its own join

The outer split rejoins after the returned scope. The private arm proves
the contract, while only the surviving arm owes the inner interface.

```c filename=nested_return_scopes.c
int pick(int *p, int flag, int z) { return 5; }
int pick_cases(int *p, int flag, int z) { return 5; }
int pick_match(int *p, int flag, int z) { return 5; }
int pick_twice(int *p, int *q, int flag, int z) { return 5; }
int pick_private(int *p, int *q, int flag, int z) { return 5; }
```

```click
verifying "nested_return_scopes.c";

predicate shared() { true }
spec enum Tag { First, Second }
resource slot(p: int32*) {
    field model: Tag;
    owns p[0..1];
}

int32 pick(int32* p, int32 flag, int32 z) {
    owns r: slot(p);
    ensures result == 5;
} by {
    step();
    if z == 0 {
        with(r) {
            if flag == 0 ensuring { fact flag != 0; } then {
                finish();
                close();
            } else {}
            have flag != 0 by close();
        }
    } else {}
    close();
}

int32 pick_cases(int32* p, int32 flag, int32 z) {
    requires flag == 0 or flag == 1;
    owns r: slot(p);
    ensures result == 5;
} by {
    step();
    if z == 0 {
        with(r) {
            if z == flag {
                have shared() by { reveal(shared()); close(); }
            } else {
                have shared() by { reveal(shared()); close(); }
            }
            have shared() by close();
            cases ensuring { fact flag == 1; } {
                flag == 0 => { finish(); close(); }
                flag == 1 => {}
            }
            have flag == 1 by close();
        }
    } else {}
    close();
}

int32 pick_match(int32* p, int32 flag, int32 z) {
    owns r: slot(p);
    ensures result == 5;
} by {
    step();
    if z == 0 {
        with(r) {
            match r.model {
                Tag::First => { finish(); close(); },
                Tag::Second => {},
            }
            have r.model == Tag::Second by close();
        }
    } else {}
    close();
}

int32 pick_twice(int32* p, int32* q, int32 flag, int32 z) {
    owns r: slot(p);
    owns s: slot(q);
    ensures result == 5;
} by {
    step();
    if z == 0 {
        with(r) {
            with(s) {
                if flag == 0 { finish(); close(); } else {}
                have flag != 0 by close();
                if flag == 1 { finish(); close(); } else {}
                have flag != 1 by close();
            }
        }
    } else {}
    close();
}

int32 pick_private(int32* p, int32* q, int32 flag, int32 z) {
    owns r: slot(p);
    owns s: slot(q);
    ensures result == 5;
} by {
    step();
    if z == 0 {
        with(r) {
            if flag == 0 {
                finish();
                with(s) { have flag == 0 by close(); }
                close();
            } else {}
            have flag != 0 by close();
        }
    } else {}
    close();
}
```

```expect
pass
```
