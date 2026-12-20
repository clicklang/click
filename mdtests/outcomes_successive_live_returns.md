# Successive calls each have an uncaught throw and a continuing return

```c filename=fork.c
int helper(int x) { return x; }
int caller(int x) {
    int a = helper(x);
    int b = helper(a);
    return b;
}
```

```click
verifying "fork.c";

int32 helper(int32 x) throws int32 {
    ensures result == x;
    exceptional ensures exception == 7;
}

int32 caller(int32 x) throws int32 {
    ensures result == x;
    exceptional ensures exception == 7;
} by {
    step();
    outcomes {
        returned => {}
        threw => { finish(); close(); }
    }
    step();
    step();
    outcomes {
        returned => {}
        threw => { finish(); close(); }
    }
    step();
    have b == x by close();
    step();
    close();
}
```

```expect
pass
```
