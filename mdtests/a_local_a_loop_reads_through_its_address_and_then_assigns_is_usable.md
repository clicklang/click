# A local a loop reads through its address and then assigns is usable

Nothing is freed. `*pp` reads the local that the pass assigns by name afterwards,
so the local may not be taken for one that every pass assigns before reading.

```c filename=t.c
struct s { int *d; };
int in_while(void) {
    int i = 0;
    int u = 0;
    int *l = 0;
    int **pp = &l;
    while (i < 3) {
        u = *pp == 0;
        l = 0;
        i = i + 1;
    }
    return u;
}
int in_for(void) {
    int u = 0;
    int *l = 0;
    int **pp = &l;
    int i;
    for (i = 0; i < 3; i = i + 1) {
        u = *pp == 0;
        l = 0;
    }
    return u;
}
int in_a_block(void) {
    int i = 0;
    int u = 0;
    int *l = 0;
    int **pp = &l;
    while (i < 3) {
        {
            u = *pp == 0;
            {
                l = 0;
            }
        }
        i = i + 1;
    }
    return u;
}
int then_continue(void) {
    int i = 0;
    int u = 0;
    int *l = 0;
    int **pp = &l;
    while (i < 3) {
        u = *pp == 0;
        l = 0;
        i = i + 1;
        continue;
    }
    return u;
}
int two_locals(void) {
    int i = 0;
    int u = 0;
    int *l = 0;
    int **pp = &l;
    int *m = 0;
    int **qq = &m;
    while (i < 3) {
        u = *pp == *qq;
        l = 0;
        m = 0;
        i = i + 1;
    }
    return u;
}
int an_element(void) {
    int i = 0;
    int u = 0;
    int *t[2];
    t[0] = 0;
    t[1] = 0;
    int **pp = &t[1];
    while (i < 3) {
        u = *pp == 0;
        t[1] = 0;
        i = i + 1;
    }
    return u;
}
int a_field(void) {
    int i = 0;
    int u = 0;
    struct s x;
    x.d = 0;
    struct s *pp = &x;
    while (i < 3) {
        u = pp->d == 0;
        x.d = 0;
        i = i + 1;
    }
    return u;
}
```

```click
verifying "t.c";

int32 in_while() {
    ensures true;
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    loop {
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
        initialize by close();
        maintain by {
            step();
        }
    }
    step_until(function.exit);
    close();
}

int32 in_for() {
    ensures true;
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    loop {
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
        initialize by close();
        maintain by {
            step();
        }
    }
    step_until(function.exit);
    close();
}

int32 in_a_block() {
    ensures true;
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    loop {
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
        initialize by close();
        maintain by {
            step();
        }
    }
    step_until(function.exit);
    close();
}

int32 then_continue() {
    ensures true;
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    loop {
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
        initialize by close();
        maintain by {
            step();
        }
    }
    step_until(function.exit);
    close();
}

int32 two_locals() {
    ensures true;
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    loop {
        invariant 0 <= i and i <= 3;
        invariant l == 0;
        decreases 3 - i;
        initialize by close();
        maintain by {
            step();
        }
    }
    step_until(function.exit);
    close();
}

int32 an_element() {
    ensures true;
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    loop {
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
        initialize by close();
        maintain by {
            step();
        }
    }
    step_until(function.exit);
    close();
}

int32 a_field() {
    ensures true;
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    loop {
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
        initialize by close();
        maintain by {
            step();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
