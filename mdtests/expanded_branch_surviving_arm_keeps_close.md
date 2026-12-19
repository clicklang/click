# The surviving C arm reaches the shared return and its closer

```c filename=early.c
int early(int x) {
    if (x == 0) { return 0; }
    return x;
}
```

```click
verifying "early.c";
int32 early(int32 x) {
    ensures result == x;
} by {
    branch {
        true => { step(); have result == 0; }
        false => {}
    }
    step();
    close();
}

```

```expect
pass
```
