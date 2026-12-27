# An `rcu_assign_pointer` body whose local `WRITE_ONCE` hides stores garbage

`WRITE_ONCE(p, __value)` declares its own `__value` and initializes it from
itself, so the pointer the caller passed is never stored.

```c filename=c_rcu_assign_pointer_storing_its_own_local_rejected.c
#define __WRITE_ONCE(x, value) ({ typeof(x) __value = (value); (*(volatile typeof(x) *)&(x)) = __value; __value; })
#define WRITE_ONCE(x, value) __WRITE_ONCE(x, value)
#define rcu_assign_pointer(p, v) ({ typeof(p) __value = (v); WRITE_ONCE(p, __value); })

int published(void) {
    int x = 1;
    int *a = &x;
    int *p = 0;
    rcu_assign_pointer(p, a);
    return p == a;
}
```

```click
verifying "c_rcu_assign_pointer_storing_its_own_local_rejected.c";

int published() { ensures result == 1; }
```

```expect
fail: read of uninitialized storage
```
