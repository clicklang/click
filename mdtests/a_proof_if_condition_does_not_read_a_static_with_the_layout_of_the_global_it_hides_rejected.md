# A proof `if` condition does not read a static with the layout of the global it hides

The static's `a` is 7, so the `else` arm for `s.a == 9` is possible.

```c filename=a_proof_if_condition_does_not_read_a_static_with_the_layout_of_the_global_it_hides_rejected.c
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
verifying "a_proof_if_condition_does_not_read_a_static_with_the_layout_of_the_global_it_hides_rejected.c" as c;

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
    if s.a == 9 {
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
fail: could not establish `0 == 1`
```
