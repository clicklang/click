# A borrowed struct is not returned with a lost field

`take` hands the whole struct back unwritten and only one field is written again.

```c filename=t.c
struct pair { int x; int y; };
void take(struct pair *p);
void both(struct pair *p) { p->x = 1; p->y = 2; take(p); p->x = 3; p->y = 4; }
void one(struct pair *p) { p->x = 1; p->y = 2; take(p); p->x = 3; }
```

```click
verifying "t.c";
extern void take(struct pair* p) {
    requires aligned(p, 4);
    consumes *p;
    produces uninitialized(*p);
}
void both(struct pair* p) {
    requires aligned(p, 4);
    owns uninitialized(*p);
}
void one(struct pair* p) {
    requires aligned(p, 4);
    owns uninitialized(*p);
}
```

```expect
fail: (in one)
```
