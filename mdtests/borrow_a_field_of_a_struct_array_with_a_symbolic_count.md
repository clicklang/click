# A call can borrow a field of `a[i]` in an array of `n` structs

The count is symbolic, in an `int`, an `unsigned long` or the byte size of a
`malloc` block. The block is whole again at `free`.

```c filename=items.c
#include <stdlib.h>

struct item {
    int key;
    int value;
};

void set(int *d);

void in_int(struct item *a, int i, int n) {
    set(&a[i].key);
    set(&a[i].value);
}

void in_size_t(struct item *a, size_t i, size_t n) {
    set(&a[i].key);
    set(&a[i].value);
}

void at_a_long(struct item *a, long i, size_t n) {
    set(&a[i].key);
    set(&a[i].value);
}

int on_the_heap(size_t n, size_t i) {
    struct item *p = malloc(n * sizeof(struct item));
    if (p == 0) {
        return 0;
    }
    p[i].value = 7;
    set(&p[i].value);
    free(p);
    return 0;
}
```

```click
verifying "items.c";

extern void set(int32* d) {
  owns d[0..1];
  ensures true;
}

void in_int(struct item* a, int32 i, int32 n) {
  requires 0 <= i;
  requires i < n;
  owns a[0..n];
  ensures true;
} by {
  step();
  step();
}

void in_size_t(struct item* a, size_t i, size_t n) {
  requires i < n;
  owns a[0u64..n];
  ensures true;
} by {
  step();
  step();
}

void at_a_long(struct item* a, int64 i, size_t n) {
  requires 0i64 <= i;
  requires i < 5i64;
  requires 5u64 <= n;
  owns a[0u64..n];
  ensures true;
} by {
  step();
  step();
}

int32 on_the_heap(size_t n, size_t i) {
  requires 1u64 <= n and n <= 100u64;
  requires i < n;
  ensures result == 0;
} by {
  step();
  step();
  branch {
    true => {
      step_until(function.exit);
      close();
    }
    false => {}
  }
  step();
  step();
  step_until(function.exit);
  close();
}
```

```expect
pass
```
