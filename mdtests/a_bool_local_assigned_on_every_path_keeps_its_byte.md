# A `_Bool` local assigned on every path keeps its byte

`look` is given the address of `o` and cannot write it. Both arms of a branch
and every pass of a loop leave `o` written by a `_Bool` store, so its byte is
0 or 1 at the join and at the loop head without a fact that says so. `raw`
writes the byte itself on one arm, so its branch states the fact both arms
prove.

```c filename=paths.c
void look(const unsigned char *p) {}

void set(unsigned char *p) { *p = 1; }

int joined(int n) {
    _Bool o;
    if (n) o = 1; else o = 0;
    look((const unsigned char *)&o);
    return o;
}

int looped(int n) {
    _Bool o = 0;
    int i = 0;
    look((const unsigned char *)&o);
    while (i < n) {
        o = !o;
        i = i + 1;
    }
    return o;
}

int raw(int n) {
    _Bool o = 0;
    if (n) set((unsigned char *)&o);
    return o;
}
```

```click
verifying "paths.c";

void look(const uint8* p) {
    views p[0..1];
}

void set(uint8* p) {
    owns *p;
    ensures *p == 1u8;
}

int32 joined(int32 n) {
    ensures result <= 1;
} by {
    step();
    branch {
        true => {
            step();
        }
        false => {
            step();
        }
    }
    step_until(function.exit);
    close();
}

int32 looped(int32 n) {
    ensures result <= 1;
} by {
    step_until(loop(0).entry);
    loop {
        decreases to_integer(n) - to_integer(i);
        invariant 0 <= i;
    }
    step_until(function.exit);
    close();
}

int32 raw(int32 n) {
    ensures result <= 1;
} by {
    step();
    step();
    branch ensuring {
        fact (&o as (uint8*))[0] <= 1u8;
    } {
        true => {
            step();
            have (&o as (uint8*))[0] <= 1u8 by close();
        }
        false => {
            have (&o as (uint8*))[0] <= 1u8 by close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
