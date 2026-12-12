# Calls use the selected switch case's facts

```c filename=switch_call.c
static long load_length(const long *p, int tag) {
    return *p;
}

long switched(const long *p, int tag) {
    switch (tag) {
    case 6:
        return load_length(p, tag);
    default:
        return 0;
    }
}
```

```click
verifying "switch_call.c";

int64 load_length(const int64 *p, int32 tag) {
    views *p;
    requires -2147483647 <= *p and *p <= 2147483647;
    requires tag == 6;
    ensures result == *p;
}

int64 switched(const int64 *p, int32 tag) {
    views *p;
    requires -2147483647 <= *p and *p <= 2147483647;
    ensures tag == 6 implies result == *p;
    ensures tag != 6 implies result == 0;
}
```

```expect
pass
```
