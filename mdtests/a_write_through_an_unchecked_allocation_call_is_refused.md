# A write through an unchecked allocation call is refused

`malloc` may return null, and nothing tests its result before the write.

```c filename=t.c
typedef unsigned long size_t;
void *malloc(size_t);
struct box { int value; };
void store(void) { ((struct box *)malloc(4))->value = 1; }
```

```click
verifying "t.c";

void store() {
    ensures true;
}
```

```expect
fail: access outside the subobject the pointer designates
```
