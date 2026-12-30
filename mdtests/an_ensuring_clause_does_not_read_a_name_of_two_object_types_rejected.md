# An `ensuring` clause does not read a name of two object types

The function gives `s` to a global and a local of different types. The clause is
read where the arms rejoin, and Click does not know which object `s` is there.

```c filename=an_ensuring_clause_does_not_read_a_name_of_two_object_types_rejected.c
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
        struct pair s;
        s.a = 7;
        s.b = 9;
        n = 3;
    }
    return 0;
}
```

```click
verifying "an_ensuring_clause_does_not_read_a_name_of_two_object_types_rejected.c";

int32 f(int32 n) {
    owns s;
    ensures result == 0;
} by {
    step();
    step();
    if n == 3 ensuring { fact s.a == 1; } then {
        have s.a == 1;
    } else {
        have s.a == 1;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: names objects of different types in this function
```
