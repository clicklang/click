# A loop body may create and destroy a member

Each pass returns the population to the count the loop head has, so the count
known before the loop is still the count after it.

```c filename=a_loop_body_may_create_and_destroy_a_member.c
void pulse(int* c) {
    int i;
    i = 0;
    while (i < 3) {
        c[0] = c[0] + 1;
        c[0] = c[0] - 1;
        i = i + 1;
    }
}
int life(void) {
    int x;
    x = 0;
    pulse(&x);
    return x;
}
```

```click
authorized resource ref(c: int32*) {}
verifying "a_loop_body_may_create_and_destroy_a_member.c";
void pulse(int32* c) {
    owns c[0..1];
    owns authority(ref(c));
    requires c[0] == 0;
    requires count(ref(c)) == 0;
    ensures c[0] == 0;
    ensures count(ref(c)) == 0;
} by {
    step(); step();
    have c[0] == count(ref(c));
    loop {
        decreases 3 - i;
        invariant 0 <= i and i <= 3;
        invariant c[0] == count(ref(c));
        maintain by {
            step();
            create(ref(c));
            step();
            destroy(ref(c));
            step();
            close();
        }
    }
    have count(ref(c)) == 0;
    step_until(function.exit);
    close();
}
int32 life() { ensures result == 0; } by {
    step(); step();
    create(authority(ref(&x)));
    step();
    destroy(authority(ref(&x)));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
