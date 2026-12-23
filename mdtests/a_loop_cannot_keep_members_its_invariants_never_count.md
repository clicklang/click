# A loop cannot keep members its invariants never count

Each pass creates a member. No invariant mentions the count, and the contract
does not report the births, so a caller would keep reading a count of 0 while
three members exist. The proof after the loop continues from the head's state,
so only the back edge can refuse this.

```c filename=a_loop_cannot_keep_members_its_invariants_never_count.c
void add(int* c) {
    int i;
    i = 0;
    while (i < 3) {
        c[0] = c[0] + 1;
        i = i + 1;
    }
}
```

```click
verifying "a_loop_cannot_keep_members_its_invariants_never_count.c";

authorized resource ref(c: int32*) {}

void add(int32* c) {
    owns c[0..1];
    owns authority(ref(c));
    requires c[0] == 0;
    requires count(ref(c)) == 0;
} by {
    step();
    step();
    loop {
        decreases 3 - i;
        invariant 0 <= i and i <= 3;
        invariant 0 <= c[0] and c[0] <= i;
        maintain by {
            step();
            create(ref(c));
            step();
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: loop state join changes resource ownership, counted resource populations
```
