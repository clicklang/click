# Returning a struct without permission is refused

`return *p;` reads `*p`, so a caller may not pass a null or a freed pointer. The
contract of `read` holds nothing, and `probe` would crash.

```c filename=read.c
struct pair { int first; int second; };

struct pair read(struct pair *p) {
    return *p;
}

int probe(void) {
    struct pair copy;
    copy = read((struct pair *)0);
    return 1;
}
```

```click
verifying "read.c";

struct pair read(struct pair* p) {
    ensures 0 == 0;
}

int32 probe() {
    ensures result == 1;
}
```

```expect
fail: missing resource fact `views p->first`
```
