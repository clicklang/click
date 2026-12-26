# A call may view a resource beside an unrelated owner

The caller holds the resource and the other memory at once, so they share no
byte. Lending the resource needs no stated separation, whatever its body reads
from its own cells, and also while another resource is open.

```c filename=a_call_may_view_a_resource_beside_an_unrelated_owner.c
struct box { int *p; int v; };
void look(int *p);
void look_box(struct box *b);
void take(int *p, int *y);
int one_owner(int *p, int *x) { look(p); *x = 3; return *x; }
void two_owners(struct box *b, int *p, int *r) { look_box(b); }
void taken_beside(int *p, int *y) { take(p, y); }
void another_is_open(int *p, int *x, int *y) { look(p); }
```

```click
verifying "a_call_may_view_a_resource_beside_an_unrelated_owner.c";

resource one(p: int32*) { owns *p; }
resource whole(b: struct box*) { owns b->p; owns b->v; owns b->p[0..b->v]; }

extern void look(int32* p) { views one(p); }
extern void look_box(struct box* b) { views whole(b); }
extern void take(int32* p, int32* y) { views one(p); owns *y; }

int32 one_owner(int32* p, int32* x) {
    owns one(p);
    owns *x;
    ensures result == 3;
}

void two_owners(struct box* b, int32* p, int32* r) {
    requires aligned(b, 8);
    owns whole(b);
    owns p[0..3];
    owns r[0..3];
}

void taken_beside(int32* p, int32* y) {
    owns one(p);
    owns *y;
}

void another_is_open(int32* p, int32* x, int32* y) {
    owns one(p);
    owns one(x);
    owns y[0..1];
} by {
    with (one(x)) { step(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
