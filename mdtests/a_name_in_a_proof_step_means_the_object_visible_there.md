# A name in a proof step means the object visible there

`s` is the global before the local is declared and after the function exits,
and the local in between. The two structs store `a` and `b` the other way round.

```c filename=a_name_in_a_proof_step_means_the_object.c
struct pair { int a; int b; };
struct rev { int b; int a; };
struct pair s;
int f(void) {
    struct rev s;
    s.a = 1;
    s.b = 2;
    return 1;
}
```

```click
verifying "a_name_in_a_proof_step_means_the_object.c";

int32 f() {
    owns s;
    requires s.a == 7;
    requires s.b == 9;
    ensures s.b == 9;
} by {
    have s.b == 9;
    step();
    step();
    step();
    have s.a + s.b == 3 by {
        have s.b == 2;
        have s.a == 1;
        close();
    }
    step_until(function.exit);
    have s.a + s.b == 16 by {
        have s.b == 9;
        have s.a == 7;
        close();
    }
    close();
}
```

```expect
pass
```
