# A contract refinement reads the contract's parameter types

The obligation `defined(&q->c)` names a member of the contract's parameter, in
the goal and in a proof written for it.

```c filename=run.c
struct S { int b; int c; };
int h(struct S *q) { int *t = &q->c; return 0; }
int use(int (*f)(struct S *), struct S *q) { return f(q); }
int top(struct S *q) { return use(&h, q); }
```

```click
verifying "run.c";

contract int32 K(struct S* q) { requires defined(&q->c); ensures result == 0; }

int32 h(struct S* q) { requires defined(&q->c); ensures result == 0; }

theorem h_is_k() {
    ensures K(&h) by {
        reveal(K(&h));
        intro() {
            have defined(&q->c);
            close();
        }
    }
}

int32 use(int32 (*f)(struct S*), struct S* q) {
    requires K(f);
    requires defined(&q->c);
    ensures result == 0;
}

int32 top(struct S* q) {
    requires defined(&q->c);
    ensures result == 0;
} by {
    apply(h_is_k());
    step_until(function.exit);
    close();
}
```

```expect
pass
```
