# A struct owned in pieces is copied whole

A call that borrows one member and returns it leaves the struct owned in
several pieces. Together they still own every byte, so a whole-struct
assignment may write or read it.

```c filename=pieces.c
struct s { int x; int y; };
struct padded { char c; int x; };
struct array { int a[5]; int b; };
struct s global;
int get(int *p) { return *p; }
int local_target(void) {
    struct s v; struct s z;
    v.x = 1; v.y = 2; z.x = 3; z.y = 4;
    get(&v.x);
    v = z;
    return v.y;
}
int padded_target(void) {
    struct padded v; struct padded z;
    v.c = 1; v.x = 2; z.c = 3; z.x = 4;
    get(&v.x);
    v = z;
    return v.x;
}
int global_target(struct s *z) {
    get(&global.x);
    global = *z;
    return global.y;
}
int array_target(struct array *p, struct array *z) {
    get(&p->a[1]);
    get(&p->a[3]);
    *p = *z;
    return p->b;
}
int array_source(struct array *p, struct array *z) {
    get(&z->a[1]);
    *p = *z;
    return p->b;
}
```

```click
verifying "pieces.c";

int32 get(int32* p) {
    views *p;
    ensures result == *p;
}
int32 local_target() { ensures result == 4; }
int32 padded_target() { ensures result == 4; }
int32 global_target(struct s* z) {
    owns global;
    views *z;
    ensures result == old(z->y);
}
int32 array_target(struct array* p, struct array* z) {
    owns *p;
    views *z;
    ensures result == old(z->b);
}
int32 array_source(struct array* p, struct array* z) {
    owns *p;
    owns *z;
    ensures result == old(z->b);
}
```

```expect
pass
```
