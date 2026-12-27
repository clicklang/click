# A struct copy forgets a member a later call may have changed

`change` keeps `x` defined but not its value, so the copy does not hold 4.

```c filename=copy.c
struct s { char tag; int x; };
void set(struct s *p) {
    p->tag = 1;
    p->x = 4;
}
void change(struct s *p) {
    p->tag = 2;
    p->x = 5;
}
int f(void) {
    struct s v;
    struct s u;
    set(&v);
    change(&v);
    u = v;
    return u.x;
}
```

```click
verifying "copy.c";

void set(struct s* p) {
    owns uninitialized(p[0..1]);
    ensures defined(p->tag);
    ensures defined(p->x);
    ensures p->x == 4;
}

void change(struct s* p) {
    owns uninitialized(p[0..1]);
    ensures defined(p->tag);
    ensures defined(p->x);
}

int32 f() {
    ensures result == 4;
}
```

```expect
fail: `ensures result == 4` failed
```
