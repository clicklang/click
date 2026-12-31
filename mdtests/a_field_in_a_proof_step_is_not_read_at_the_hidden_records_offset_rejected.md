# A field in a proof step is not read at the hidden record's offset

The static `s` holds 6 in `b`. Its `b` is where the hidden local has `a`.

```c filename=a_field_in_a_proof_step_is_not_read_at_the_hidden_records_offset_rejected.c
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
verifying "a_field_in_a_proof_step_is_not_read_at_the_hidden_records_offset_rejected.c";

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
    have s.a == 6;
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish
```
