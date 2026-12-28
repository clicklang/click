# A struct copy refuses a member no call promised `defined`

`set` promises `tag` and says nothing of whether `x` was written.

```c filename=copy.c
struct s { char tag; int x; };
void set(struct s *p) {
    p->tag = 1;
    p->x = 4;
}
int f(void) {
    struct s v;
    struct s u;
    set(&v);
    u = v;
    return u.tag;
}
```

```click
verifying "copy.c";

void set(struct s* p) {
    owns uninitialized(p[0..1]);
    ensures defined(p->tag);
}

int32 f() {
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
