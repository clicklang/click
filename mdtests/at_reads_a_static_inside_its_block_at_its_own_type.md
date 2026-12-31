# `at` reads a static inside its block at its own type

A static in a block has the name of a global and another type. At a point
inside the block the name means the static, and after it the global.

```c filename=at_reads_a_static_inside_its_block_at_its_own_type.c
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
verifying "at_reads_a_static_inside_its_block_at_its_own_type.c" as c;

int32 f(int32 n) {
    owns s;
    owns c::f::s;
    ensures at(statement(1).exit, s.a) == 1;
    ensures at(statement(2).statement(2).exit, s.a) == 7;
    ensures at(statement(2).statement(2).exit, s.b) == 9;
    ensures s.a == 1;
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    have s.a == 7;
    step_until(function.exit);
    close();
}
```

```expect
pass
```
