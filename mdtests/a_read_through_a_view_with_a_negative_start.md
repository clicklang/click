# A read through a view with a negative start

The element before the base is readable under `views a[-1..1]`.

```c filename=a_read_through_a_view_with_a_negative_start.c
int32 probe(int32 a[]) {
    return a[-1];
}
```

```click
verifying "a_read_through_a_view_with_a_negative_start.c";

int32 probe(int32 a[]) {
    views a[-1..1];
    ensures result == a[-1];
}
```

```expect
pass
```
