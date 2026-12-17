# Finish switches from a return arm's interface to the contract goal

The first rewrite uses the interface. The second rewrite uses the returned
function's postcondition. Resource steps after `finish()` must not change
which goal the first rewrite sees. The continuing arm still owes the interface.

```c filename=finish_return_interface.c
int by_if(int n, int m) { return n; }
int by_cases(int n, int m) { return n; }
int by_match(int n, int m) { return n; }
```

```click
verifying "finish_return_interface.c";
resource box() { field value: int32; }

int by_if(int n, int m) {
    requires n == m;
    requires n == 0 or n == 1;
    ensures result == n;
    owns r: box();
} by {
    step_until(function.exit);
    if n == 0 ensuring { fact m == 1; } then {
        rewrite(m, n);
        finish();
        unfold(r);
        fold(r);
        rewrite(n, m);
        close();
    } else {
        have m == 1;
    }
    have m == 1 by close();
    close();
}

int by_cases(int n, int m) {
    requires n == m;
    requires n == 0 or n == 1 or n == 2;
    ensures result == n;
    owns r: box();
} by {
    step_until(function.exit);
    cases ensuring { fact m != 0; } {
        n == 0 => {
            rewrite(m, n);
            finish();
            unfold(r);
            fold(r);
            rewrite(n, m);
            close();
        },
        n == 1 => { have m != 0; },
        n == 2 => { have m != 0; },
    }
    have m != 0 by close();
    close();
}

spec enum Side { Left, Middle, Right }
function side(n: int32) -> Side { if n == 0 { Side::Left } else { if n == 1 { Side::Middle } else { Side::Right } } }
int by_match(int n, int m) {
    requires side(n) == Side::Left implies n == 0;
    requires side(n) == Side::Middle implies n == 1;
    requires side(n) == Side::Right implies n == 2;
    requires n == m;
    requires n == 0 or n == 1 or n == 2;
    ensures result == n;
    owns r: box();
} by {
    step_until(function.exit);
    match side(n) ensuring { fact m != 0; } {
        Side::Left => {
            rewrite(m, n);
            finish();
            unfold(r);
            fold(r);
            rewrite(n, m);
            close();
        },
        Side::Middle => { have m != 0; },
        Side::Right => { have m != 0; },
    }
    have m != 0 by close();
    close();
}
```
```expect
pass
```
