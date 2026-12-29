# A resource held at least once shows its memory

A count known to be positive holds an instance of the body, so its memory can be
read. `first_if_any` learns that only in one branch, and observes the resource
there.

```c filename=t.c
int first(int *p, int count) {
    return *p;
}
int first_if_any(int *p, int count) {
    if (count > 0) {
        return *p;
    }
    return 0;
}
```

```click
verifying "t.c";
resource cell(p: int32*) {
    owns *p;
}
int32 first(int32* p, int32 count) {
    requires 1 <= count;
    owns count of cell(p);
    ensures result == *p;
}
int32 first_if_any(int32* p, int32 count) {
    requires 0 <= count;
    owns count of cell(p);
    ensures 0 == 0;
} by {
    if (count > 0) {
        observe(count of cell(p));
        step_until(function.exit);
        close();
    } else {
        step_until(function.exit);
        close();
    }
}
```

```expect
pass
```
