# A field in a proof step is the static record's

In the block `s` is the static, whose struct lists its fields in another order
than the struct of the local it hides.

```c filename=a_field_in_a_proof_step_is_the_static_records.c
struct pair {
    int a;
    int b;
};

struct rev {
    int b;
    int a;
};

int f(void) {
    int z;
    struct pair s;
    s.a = 1;
    s.b = 2;
    {
        static struct rev s;
        s.a = 5;
        s.b = 6;
        z = 1;
    }
    z = s.a;
    return z;
}
```

```click
verifying "a_field_in_a_proof_step_is_the_static_records.c";

int32 f() {
    owns s;
    ensures result == 1;
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    have s.a == 5;
    have s.b == 6;
    step();
    step();
    have s.a == 1;
    step_until(function.exit);
    close();
}
```

```expect
pass
```
