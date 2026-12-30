# An `ensuring` clause reads other names where a name has two object types

Only a clause that reads the shared name is refused.

```c filename=an_ensuring_clause_reads_other_names_where_a_name_has_two_object_types.c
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
verifying "an_ensuring_clause_reads_other_names_where_a_name_has_two_object_types.c";

int32 f(int32 n) {
    owns s;
    ensures result == 0;
} by {
    step();
    step();
    if n == 3 ensuring { fact n == n; } then {
        have n == n;
    } else {
        have n == n;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
