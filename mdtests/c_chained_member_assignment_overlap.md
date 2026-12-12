# Reject two unsequenced stores to the same field

```c filename=members.c
struct pair { int32 x; int32 y; };
void set(struct pair *p) {
    p->x = p->x = 0;
}
```

```click
verifying "members.c";
```

```expect
fail: an assignment expression and an unsequenced operand read are not supported
```
