# A contract does not read a static with the layout of a later one

The later static's layout would find `b`, which is 6, where `a` is.

```c filename=a_contract_does_not_read_a_static_with_the_layout_of_a_later_one_rejected.c
struct pair {
    int a;
    int b;
};

struct rev {
    int b;
    int a;
};

int f(void) {
    static struct pair s;
    {
        static struct rev s;
    }
    return 0;
}
```

```click
verifying "a_contract_does_not_read_a_static_with_the_layout_of_a_later_one_rejected.c" as c;

int32 f() {
    views s;
    requires s.a == 5;
    requires s.b == 6;
    ensures at(statement(0).exit, s.a) == 6;
}
```

```expect
fail: unclosed goal
```
