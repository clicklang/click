# Distinct objects have distinct addresses

Two objects' starts differ as integers, and neither is zero. C pointer values
stay in their objects, so a C comparison of two elements, or of an element with
null, is decided too, at any index.

```c filename=distinct_objects_have_distinct_addresses.c
int a[4];
int b[4];

int same_start(void) { return (unsigned long)a == (unsigned long)b; }

int same_element(void) { return &a[3] == &b[2]; }

int null_element(void) { return &a[3] == 0; }

int element_is_true(void) { if (&a[3]) return 1; return 0; }
```

```click
verifying "distinct_objects_have_distinct_addresses.c";

int32 same_start() {
    ensures result == 0;
    ensures &a[0] != &b[0];
    ensures address(a) != 0u64;
}

int32 same_element() {
    ensures result == 0;
}

int32 null_element() {
    ensures result == 0;
}

int32 element_is_true() {
    ensures result == 1;
}
```

```expect
pass
```
