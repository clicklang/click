# An uninitialized view cannot justify a typed load

```c filename=uninitialized_view.c
int get(const int *p) { return *p; }
```

```click
verifying "uninitialized_view.c";

int32 get(const int32* p) {
    views uninitialized(p[0..1]);
    ensures true;
}
```

```expect
fail: read of uninitialized storage
```
