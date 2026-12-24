# An `rcu_assign_pointer` with a local of its own stores its argument

```c filename=c_rcu_assign_pointer_stores_its_argument.c
#define __WRITE_ONCE(x, value) ({ typeof(x) __value = (value); (*(volatile typeof(x) *)&(x)) = __value; __value; })
#define WRITE_ONCE(x, value) __WRITE_ONCE(x, value)
#define rcu_assign_pointer(p, v) ({ typeof(p) __new = (v); WRITE_ONCE(p, __new); })

int published(void) {
    int x = 1;
    int *a = &x;
    int *p = 0;
    rcu_assign_pointer(p, a);
    return p == a;
}
```

```click
verifying "c_rcu_assign_pointer_stores_its_argument.c";

int published() { ensures result == 1; }
```

```expect
pass
```
