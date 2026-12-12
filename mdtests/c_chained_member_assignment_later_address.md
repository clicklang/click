# Reject a later address of the base of a chained field assignment

```c filename=members.c
struct pair { int32 x; int32 y; };
void set(struct pair *p) {
    { p->x = p->y = 0; }
    struct pair **alias = &p;
}
```

```click
verifying "members.c";
```

```expect
fail: cannot take the address of chained assignment base parameter
```
