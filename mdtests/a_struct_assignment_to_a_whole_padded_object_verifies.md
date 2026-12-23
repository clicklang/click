# A struct assignment to a whole padded object verifies

Owning the object includes its padding, and so do the clauses of scalar
fields, which reach the padding after them.

```c filename=copy.c
struct bytes { unsigned char m[3]; int b; };
struct s { char a; int b; };
void whole(struct bytes *d, struct bytes *e) {
    *d = *e;
}
void by_fields(struct s *d, struct s *e) {
    *d = *e;
}
```

```click
verifying "copy.c";
void whole(struct bytes* d, struct bytes* e) {
    owns d[0..1];
    views e[0..1];
    ensures d->b == e->b;
}
void by_fields(struct s* d, struct s* e) {
    owns d->a;
    owns d->b;
    views e[0..1];
    ensures d->b == e->b;
}
```

```expect
pass
```
