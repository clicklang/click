# A loop invariant reads the static its loop sees

The loop is inside the block of a static with the name of a global and another
type. The invariant reads the static at its own type.

```c filename=a_loop_invariant_reads_the_static_its_loop_sees.c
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
verifying "a_loop_invariant_reads_the_static_its_loop_sees.c" as c;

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
        invariant s.a == 7;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
