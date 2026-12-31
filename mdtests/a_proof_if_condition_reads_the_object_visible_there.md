# A proof `if` condition reads the object visible there

The `if` starts inside the block of a static with the name of a global and
another type. Its condition reads the static, whose `a` is 7, so the other arm
is impossible.

```c filename=a_proof_if_condition_reads_the_object_visible_there.c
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
    }
    return 0;
}
```

```click
verifying "a_proof_if_condition_reads_the_object_visible_there.c" as c;

int32 f(int32 n) {
    owns s;
    owns c::f::s;
    ensures result == 0;
} by {
    step();
    step();
    step();
    step();
    step();
    if s.a == 7 {
        step_until(function.exit);
        close();
    } else {
        have 0 == 1;
        step_until(function.exit);
        close();
    }
}
```

```expect
pass
```
