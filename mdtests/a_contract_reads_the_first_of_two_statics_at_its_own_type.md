# A contract reads the first of two statics at its own type

Two statics have one name and different types. A contract names the first.

```c filename=a_contract_reads_the_first_of_two_statics_at_its_own_type.c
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
verifying "a_contract_reads_the_first_of_two_statics_at_its_own_type.c" as c;

int32 f() {
    views s;
    requires s.a == 5;
    requires s.b == 6;
    ensures at(statement(0).exit, s.a) == 5;
}
```

```expect
pass
```
