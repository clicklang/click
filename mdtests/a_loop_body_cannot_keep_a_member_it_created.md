# A loop body cannot keep a member it created

Each pass adds one to `c[0]` and creates one member, so `c[0] == count(ref(c))`
holds at every back edge. The next pass reads the count at the loop head, which
is the count before the loop. If the back edge ignored the extra member, `add`
would prove `c[0] == 0` and `life` would prove it returns 0. Compiled and run,
`life` returns 3. A body whose population ends each pass unchanged is
`mdtests/a_loop_body_may_create_and_destroy_a_member.md`.

```c filename=a_loop_body_cannot_keep_a_member_it_created.c
void add(int* c) {
    int i;
    i = 0;
    while (i < 3) {
        c[0] = c[0] + 1;
        i = i + 1;
    }
}
int life(void) {
    int x;
    x = 0;
    add(&x);
    return x;
}
```

```click
authorized resource ref(c: int32*) {}
verifying "a_loop_body_cannot_keep_a_member_it_created.c";
void add(int32* c) {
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
            step(); create(ref(c));
            step();
            close();
        }
    }
    have c[0] == count(ref(c)); have count(ref(c)) == 0;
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
fail: loop state join changes resource ownership, counted resource populations
```
