# A nested proof joins at the same point before and after return

Only the nonzero arm continues to the next fact. The split with `ensuring` uses
`finish()` to prove the enclosing proposition without owing the nonzero fact.

```c filename=joins.c
int32 identity(int32 x) { return x; }
```

```click
verifying "joins.c";

spec enum Flag { A(int32), B }

int32 identity(int32 x) {
    ensures result == x;
} by {
    have x == x by {
        if x == 0 { close(); } else {}
        have x != 0;
        close();
    }
    have x == x by {
        cases {
            x == 0 => { close(); }
            x != 0 => {}
        }
        have x != 0;
        close();
    }
    have x == x by {
        match Flag::A(x) {
            Flag::A(value) => { have x == value; close(); }
            Flag::B => { close(); }
        }
    }
    have x == x by {
        if x == 0 ensuring { fact x != 0; } then {
            finish();
            close();
        } else {}
        have x != 0;
        close();
    }
    step_until(function.exit);
    have x == x by {
        if x == 0 { close(); } else {}
        have x != 0;
        close();
    }
}
```

```expect
pass
```
