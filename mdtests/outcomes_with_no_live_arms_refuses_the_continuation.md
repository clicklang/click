# Both call outcomes leave the function
```c filename=caller.c
int32 helper(int32 x) { return x; }
int32 caller(int32 x) {
    int32 y = helper(x);
    return y;
}
```
```click
verifying "caller.c";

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
        returned => { step(); step(); }
        threw => {}
    }
    have x == x;
    close();
}
```

```expect
fail: no `outcomes` arm reaches the continuation
```
