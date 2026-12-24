# A caller owes a requirement on a global's byte

The byte address of a global names the global's own storage, so a caller that
has just stored 7 there does not meet a requirement that the byte is at most 1.

```c filename=global_bytes.c
int count;

int small(void) { return 0; }

int caller(void) { count = 7; return small(); }
```

```click
verifying "global_bytes.c";

int32 small() {
    views count;
    requires ((&count) as (uint8*))[0] <= 1u8;
    ensures result == 0;
}

int32 caller() {
    owns count;
    ensures result == 0;
}
```

```expect
fail: explicit prerequisite proof
```
