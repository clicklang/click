# A call shows a member address of a displaced argument

`field(q + i)` owes `defined(&(q + i)->c)`: the bounds of `q` cover the member
of element `i`. The requirement keeps the bounds of the argument, so memory
held through `q`, or through a pointer read from a struct, shows it.

```c filename=displaced.c
struct S { int b; int c; };
struct A { int k; int a[3]; struct S s; };
struct N { struct S *p; };

int field(struct S *q) { int *r = &q->c; return 0; }
int array(struct A *q) { int *r = q->a; return 0; }
int record(struct A *q) { struct S *r = &q->s; return 0; }

int next(struct S *q) { return field(q + 1); }
int at_index(struct S *q, int i) { return field(q + i); }
int after_index(struct S *q, int i) { return field(q + i + 1); }
int before(struct S *q) { return field(q - 1); }
int loaded(struct N *x) { return field(x->p + 1); }
int next_array(struct A *q) { return array(q + 1); }
int next_record(struct A *q) { return record(q + 1); }
int each(struct S *q, int n) {
    int i = 0;
    while (i < n) {
        field(q + i);
        i = i + 1;
    }
    return 0;
}
```

```click
verifying "displaced.c";

int32 field(struct S* q) { requires defined(&q->c); ensures result == 0; }
int32 array(struct A* q) { requires defined(q->a); ensures result == 0; }
int32 record(struct A* q) { requires defined(&q->s); ensures result == 0; }

int32 next(struct S* q) { owns q[0..2]; ensures result == 0; }
int32 at_index(struct S* q, int32 i) { views q[0..4]; requires 0 <= i and i < 4; ensures result == 0; }
int32 after_index(struct S* q, int32 i) { views q[0..4]; requires 0 <= i and i < 3; ensures result == 0; }
int32 before(struct S* q) { views q[-1..1]; ensures result == 0; }
int32 loaded(struct N* x) { views x->p; views (x->p)[0..2]; ensures result == 0; }
int32 next_array(struct A* q) { views q[0..2]; ensures result == 0; }
int32 next_record(struct A* q) { views q[0..2]; ensures result == 0; }
int32 each(struct S* q, int32 n) {
    views q[0..n];
    requires 0 <= n;
    ensures result == 0;
} by {
    step_until(statement(1).entry);
    loop {
        invariant 0 <= i;
        invariant i <= n;
        decreases n - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
