# A pointer a call returned is freed with the pointer it equals

`id` promises `result == x`, so `r` holds the address of the block `free(p)` ends, and comparing `r` afterwards uses an indeterminate value (C11 6.2.4p2). The verifier knows `r` under its own name; the equality ties it to the freed block. Without this rule Click proved results that gcc at `-O1` does not give.

```c filename=a_freed_pointer_returned_by_a_call_is_refused.c
void free(void *ptr);

int *id(int *x) { return x; }

int h(int *p) {
    int *r = id(p);
    free(p);
    if (r == 0) {
        return 1;
    }
    return 0;
}
```

```click
verifying "a_freed_pointer_returned_by_a_call_is_refused.c";

int32* id(int32* x) {
    ensures result == x;
}

int32 h(int32* p) {
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation: its value is indeterminate after the free
  operation: `r == 0`
```
