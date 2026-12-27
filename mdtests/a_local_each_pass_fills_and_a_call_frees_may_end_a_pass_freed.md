# A local each pass fills and a call frees may end a pass freed

Every pass writes the local before it reads it, by name or through its address, and a
call that consumes its block frees it. No pass uses the pointer the last one left.
What follows the free in the pass, or an inner loop around it, changes nothing.

```c filename=t.c
#include <stdlib.h>
int *get(void);
void drop(int *p);
void make(int **out);
void make_node(int **out);
void drop_node(int *p);
int out_parameter(void) {
    int i = 0;
    int *d = 0;
    while (i < 3) {
        make(&d);
        drop(d);
        i = i + 1;
    }
    return 0;
}
int in_a_resource(void) {
    int i = 0;
    int *d = 0;
    while (i < 3) {
        make_node(&d);
        drop_node(d);
        i = i + 1;
    }
    return 0;
}
int two(void) {
    int i = 0;
    int *d = 0;
    int *e = 0;
    while (i < 3) {
        make(&d);
        make(&e);
        drop(d);
        drop(e);
        i = i + 1;
    }
    return 0;
}
int result(void) {
    int i = 0;
    int *d = 0;
    int **pp = &d;
    while (i < 3) {
        d = get();
        drop(d);
        i = i + 1;
    }
    return 0;
}
int another_name(void) {
    int i = 0;
    int *d = 0;
    int **pp = &d;
    int *m = 0;
    while (i < 3) {
        d = get();
        m = d;
        drop(m);
        m = 0;
        i = i + 1;
    }
    return 0;
}
int then_another_block(void) {
    int i = 0;
    int *d = 0;
    int *w = 0;
    while (i < 3) {
        make(&d);
        drop(d);
        w = malloc(4);
        if (w != 0) {
            free(w);
            w = 0;
        }
        i = i + 1;
    }
    return 0;
}
int then_a_loop(void) {
    int i = 0;
    int j = 0;
    int *d = 0;
    while (i < 3) {
        make(&d);
        drop(d);
        j = 0;
        while (j < 2) {
            j = j + 1;
        }
        i = i + 1;
    }
    return 0;
}
int in_an_inner_loop(void) {
    int i = 0;
    int j = 0;
    int *d = 0;
    while (i < 3) {
        j = 0;
        while (j < 2) {
            make(&d);
            drop(d);
            j = j + 1;
        }
        i = i + 1;
    }
    return 0;
}
int an_inner_loop_only_assigns(void) {
    int i = 0;
    int j = 0;
    int l = 0;
    int *d = 0;
    int *w = 0;
    while (i < 3) {
        make(&w);
        drop(w);
        w = 0;
        i = i + 1;
    }
    i = 0;
    while (i < 3) {
        j = 0;
        while (j < 2) {
            l = 0;
            while (l < 2) {
                w = 0;
                l = l + 1;
            }
            j = j + 1;
        }
        make(&d);
        drop(d);
        d = 0;
        i = i + 1;
    }
    return 0;
}
```

```click
verifying "t.c";

extern int32* get() {
    produces result[0..1];
    produces allocation(result, 4);
    ensures result != 0;
}
extern void drop(int32* p) {
    consumes p[0..1];
    consumes allocation(p, 4);
    requires p != 0;
}
extern void make(int32** out) {
    owns out[0..1];
    ensures out[0] != 0;
    produces out[0][0..1];
    produces allocation(out[0], 4);
}
resource node(x: int32*) {
    owns x[0..1];
    owns allocation(x, 4);
}
extern void make_node(int32** out) {
    owns out[0..1];
    ensures out[0] != 0;
    produces node(out[0]);
}
extern void drop_node(int32* p) { consumes node(p); }

int32 out_parameter() {
    ensures true;
} by {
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
            step();
        }
    }
    step_until(function.exit);
    close();
}

int32 in_a_resource() {
    ensures true;
} by {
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
            step();
        }
    }
    step_until(function.exit);
    close();
}

int32 two() {
    ensures true;
} by {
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
            step();
            step();
            step();
        }
    }
    step_until(function.exit);
    close();
}

int32 result() {
    ensures true;
} by {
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
            step();
        }
    }
    step_until(function.exit);
    close();
}

int32 another_name() {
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
            step();
            step();
            step();
        }
    }
    step_until(function.exit);
    close();
}

int32 then_another_block() {
    ensures true;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
    }
}

int32 then_a_loop() {
    ensures true;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
        maintain by {
            step_until(loop(1).entry);
            loop {
                invariant 0 <= i and i < 3;
                invariant 0 <= j and j <= 2;
                decreases 2 - j;
            }
        }
    }
}

int32 in_an_inner_loop() {
    ensures true;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
        maintain by {
            step_until(loop(1).entry);
            loop {
                invariant 0 <= i and i < 3;
                invariant 0 <= j and j <= 2;
                decreases 2 - j;
            }
        }
    }
}

int32 an_inner_loop_only_assigns() {
    ensures true;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
    }
    step_until(loop(1).entry);
    loop {
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
        maintain by {
            step_until(loop(2).entry);
            loop {
                invariant 0 <= i and i < 3;
                invariant 0 <= j and j <= 2;
                decreases 2 - j;
                maintain by {
                    step_until(loop(3).entry);
                    loop {
                        invariant 0 <= i and i < 3;
                        invariant 0 <= j and j < 2;
                        invariant 0 <= l and l <= 2;
                        decreases 2 - l;
                    }
                }
            }
        }
    }
}
```

```expect
pass
```
