# A loop invariant does not read a static with the layout of the global it hides

The static's `a` is 7. The global's layout would find 9 there.

```c filename=a_loop_invariant_does_not_read_a_static_with_the_layout_of_the_global_it_hides_rejected.c
struct pair {
    int a;
    int b;
};

struct rev {
    int b;
    int a;
};

struct rev s;

int f(int n) {
    int i = 0;
    s.a = 1;
    s.b = 2;
    {
        static struct pair s;
        s.a = 7;
        s.b = 9;
        while (i < 3) {
            i = i + 1;
        }
    }
    return 0;
}
```

```click
verifying "a_loop_invariant_does_not_read_a_static_with_the_layout_of_the_global_it_hides_rejected.c" as c;

int32 f(int32 n) {
    owns s;
    owns c::f::s;
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases 3 - i;
        invariant 0 <= i and i <= 3;
        owns c::f::s;
        invariant s.a == 9;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `s->a == 9`
```
