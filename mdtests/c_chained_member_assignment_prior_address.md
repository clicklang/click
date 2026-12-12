# Reject an address taken before a chained field assignment

```c filename=members.c
struct pair { int32 x; int32 y; };
void set(struct pair *p) {
    struct pair **alias = &p;
    p->x = p->y = 0;
}
```

```click
verifying "members.c";
```

```expect
fail: an assignment expression and an unsequenced operand read are not supported
```
