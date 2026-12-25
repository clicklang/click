# Returning a struct with only some members viewed is refused

The copy a `return *p;` makes reads every member of the struct, so a view of one
of them does not permit it.

```c filename=read.c
struct pair { int first; int second; };

struct pair read(struct pair *p) {
    return *p;
}
```

```click
verifying "read.c";

struct pair read(struct pair* p) {
    views p->first;
    ensures result.first == p->first;
}
```

```expect
fail: missing resource fact `views p->second`
```
