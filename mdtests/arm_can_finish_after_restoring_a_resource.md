# An arm can finish after restoring a resource

The first arm restores its resource before choosing to prove the enclosing
function's postcondition. The sibling reaches the shared continuation.

```c filename=finish_after_scope.c
int pick(int *p, int flag) {
    if (flag == 0) { return 7; }
    return 5;
}
```

```click
verifying "finish_after_scope.c";

resource slot(p: int32*) {
    field model: int32;
    owns p[0..1];
}

int32 pick(int32* p, int32 flag) {
    owns r: slot(p);
    ensures result == 5 or result == 7;
} by {
    if flag == 0 ensuring { fact flag != 0; } then {
        with(r) {
            have flag == 0 by close();
        }
        finish();
        step();
        step();
        close();
    } else {
        step();
    }
    have flag != 0 by close();
    step();
    step();
    close();
}
```

```expect
pass
```
