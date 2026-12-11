# An indexed local read exposes its initialization condition

```c filename=initialized.c
int32 local(int32 i) {
    int32 a[2];
    a[0] = 7;
    return a[i];
}
```

```click checked-only
verifying "initialized.c";
int32 local(int32 i) {
    requires i == 0;
    ensures result == 7;
} by {
    step();
    step();
    step() {
        requires 0 <= i and i < 2 by { rewrite(i, 0); close(); }
        requires defined(a[i]) by close();
    }
    close();
}

termination by {
    check_termination_local("local");
    check_termination_component("local", normal);
    check_termination_callbacks();
    close();
}
```

```expect
pass
```
