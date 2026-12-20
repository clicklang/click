# A named load refers to the value before a store

```c filename=store.c
void store(int *p) {
    *p = 6;
}
```

```click
verifying "store.c";

void store(int32* p) {
    owns *p;
    requires *p == 5;
    ensures *p == 6;
} by {
    have five: *p == 5;
    step();
    have five by close();
    have *p == 6;
}
```

```expect
pass
```
