# Apply a resource tactic on a thrown outcome

The caller still holds the resource after the call throws. The tactic uses
that resource and the payload, both through the arm binding and through
`exception`, to establish a fact for the exceptional postcondition.

```c filename=user_tactic_at_throw.c
int helper(int x) { return x; }
int caller(int *p, int x) { return helper(x); }
```

```click
verifying "user_tactic_at_throw.c";

tactic check_cell(p: int32*, n: int32) {
    owns *p;
    requires *p == 7;
    requires n == 7;
    ensures *p == n;
} by {
    have *p == n;
}

int helper(int x) throws int32 {
    ensures result == x;
    exceptional ensures exception == 7;
}

int caller(int* p, int x) throws int32 {
    owns *p;
    requires *p == 7;
    ensures result == x;
    exceptional ensures exception == 7;
} by {
    outcomes {
        returned => { step(); close(); }
        threw(error) => {
            check_cell(p, error);
            check_cell(p, exception);
            have *p == exception;
            close();
        }
    }
}
```

```expect
pass
```
