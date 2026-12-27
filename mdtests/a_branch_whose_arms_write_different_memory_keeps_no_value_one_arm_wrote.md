# A branch whose arms write different memory keeps no value one arm wrote

One arm may change `a` and the other `b`, so after the join neither still has
its entry value, though each arm keeps the other global.

```c filename=arms.c
int a;
int b;
void set(int *d);
int f(int c) {
    if (c) { set(&a); } else { set(&b); }
    return a;
}
```

```click
verifying "arms.c" as file;
extern void set(int32* d) { owns *d; }

int32 f(int32 c) {
    owns file::a;
    owns file::b;
    requires file::a == 5;
    ensures result == 5;
} by {
    branch {
        true => { step(); }
        false => { step(); }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: result == 5
```
