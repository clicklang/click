# An indexed local read exposes its initialization condition

```c filename=initialized.c
int32 local(int32 i) {
    int32 a[2];
    a[0] = 7;
    return a[i];
}
```

```click
verifying "initialized.c";
int32 local(int32 i) {
    requires i == 0;
    ensures result == 7;
} by {
    step();
    step();
    step() { requires defined(a[i]) by close(); }
    close();
}
```

```expect
pass
```
