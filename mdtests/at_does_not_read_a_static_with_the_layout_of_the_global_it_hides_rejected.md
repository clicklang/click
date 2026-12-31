# `at` does not read a static with the layout of the global it hides

A static in a block has the name of a global and another type. At a point
inside the block the name means the static, and after it the global.

```c filename=at_does_not_read_a_static_with_the_layout_of_the_global_it_hides_rejected.c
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
    s.a = 1;
    s.b = 2;
    {
        static struct pair s;
        s.a = 7;
        s.b = 9;
        n = 3;
        n = 4;
    }
    return 0;
}
```

```click
verifying "at_does_not_read_a_static_with_the_layout_of_the_global_it_hides_rejected.c" as c;

int32 f(int32 n) {
    owns s;
    owns c::f::s;
    ensures at(statement(2).statement(2).exit, s.a) == 9;
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail: unclosed goal
```
