# A loop cannot keep named members it created

Each pass creates a member with a field. The loop head holds none of them, and
the next pass and the code after the loop would read a count that misses them.

```c filename=a_loop_cannot_keep_named_members_it_created.c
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
verifying "a_loop_cannot_keep_named_members_it_created.c";

authorized resource ref(c: int32*) { field serial: int32; }

void add(int32* c) {
    owns c[0..1];
    owns authority(ref(c));
    requires c[0] == 0;
    requires count(ref(c)) == 0;
    requires defined(count(ref(c)) + 1);
} by {
    step();
    step();
    loop {
        decreases 3 - i;
        invariant 0 <= i and i <= 3;
        invariant 0 <= c[0] and c[0] <= i;
        invariant defined(count(ref(c)) + 1);
        maintain by {
            step();
            let m = create(ref(c), { serial: i });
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
