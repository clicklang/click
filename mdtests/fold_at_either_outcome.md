# A resource can be folded and reopened on either function outcome

The contract lends one cell across the call. Each path temporarily packages it
and returns its memory to the caller. No preliminary tactic is needed to make
the thrown path usable.

```c filename=sample.c
int helper(int n) { return 0; }
int sample(int n, int *p) { return helper(n) + 1; }
```

```click
verifying "sample.c";

resource cell(p: int32*) {
    field value: int32;
    owns *p;
    fact *p == value;
}

resource wrapper(p: int32*) {
    owns *p;
    fact *p == 7;
}

tactic check_cell(p: int32*) {
    owns *p;
    requires *p == 7;
    ensures *p == 7;
} by { have *p == 7; }

int32 helper(int32 n) throws int32 {
    ensures result == 0;
    exceptional ensures exception == 7;
}

int32 sample(int32 n, int32* p) throws int32 {
    owns *p;
    requires *p == 7;
    ensures result == 1;
    exceptional ensures exception == 7;
} by {
    outcomes {
        returned(v) => {
            step();
            fold(wrapper(p));
            with(wrapper(p)) {
                check_cell(p);
            }
            unfold(wrapper(p));
        }
        threw(e) => {
            let c = fold(cell(p), { value: 7 });
            with(c) {
                check_cell(p);
            }
            unfold(c);
        }
    }
}
```

```expect
pass
```
