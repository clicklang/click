# A returned split uses the witness bound in its enclosing arm

Each private arm proves the contract. Only the other arm reaches the
following assertion, which still names the original witness.

```c filename=returned_bindings.c
int direct(int flag) { return 5; }
int nested(int flag, int z) { return 5; }
int scoped(int *p, int flag, int z) { return 5; }
int opened(int *p, int z) { return 5; }
```

```click
verifying "returned_bindings.c";

spec enum Tag { First, Second }
function classify(i: int32) -> Tag { Tag::First }

resource slot(p: int32*) {
    field x: int32;
    owns p[0..1];
    fact p[0] == x;
}

int32 direct(int32 flag) {
    requires exists (v: int32) { v == flag };
    ensures result == 5;
} by {
    step();
    let k = obtain(exists (v: int32) { v == flag });
    match classify(k) {
        Tag::First => { finish(); close(); },
        Tag::Second => {},
    }
    have classify(k) == Tag::Second by close();
    close();
}

int32 nested(int32 flag, int32 z) {
    ensures result == 5;
} by {
    step();
    if z == 0 {
        have exists (v: int32) { v == flag } by { witness(flag); close(); }
        let k = obtain(exists (v: int32) { v == flag });
        match classify(k) {
            Tag::First => { finish(); close(); },
            Tag::Second => {},
        }
        have classify(k) == Tag::Second by close();
    } else {
        have exists (v: int32) { v == z } by { witness(z); close(); }
        let k = obtain(exists (v: int32) { v == z });
        have exists (w: int32) { w == k } by { witness(k); close(); }
        let j = obtain(exists (w: int32) { w == k });
        cases {
            j == 0 => { finish(); close(); }
            j != 0 => {}
        }
        have j != 0 by close();
    }
    close();
}

int32 scoped(int32* p, int32 flag, int32 z) {
    requires exists (v: int32) { v == flag };
    owns r: slot(p);
    ensures result == 5;
} by {
    step();
    if z == 0 {
        with(r) {
            let k = obtain(exists (v: int32) { v == flag });
            if k == 0 { finish(); close(); } else {}
            have k != 0 by close();
        }
    } else {}
    close();
}

int32 opened(int32* p, int32 z) {
    owns r: slot(p);
    ensures result == 5;
} by {
    step();
    if z == 0 {
        let { x: k } = unfold(r);
        if k == 0 { finish(); fold(r); close(); } else {}
        have k != 0 by close();
        fold(r);
    } else {}
    close();
}
```

```expect
pass
```
