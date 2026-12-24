# Returning a struct reads it with permission

A `return *p;` of a struct copies every member. A view of the whole struct,
or a resource that holds it, permits the copy, whether the proof folds the
resource before the return or after it.

```c filename=read.c
struct pair { int first; int second; };

struct pair read(struct pair *p) {
    return *p;
}

struct pair read_const(const struct pair *p) {
    return *p;
}

struct pair read_held(struct pair *p) {
    return *p;
}
```

```click
verifying "read.c";

resource held(p: struct pair*) {
    field second: int32;
    owns *p;
    fact p->second == second;
}

struct pair read(struct pair* p) {
    views *p;
    ensures result.first == p->first;
    ensures result.second == p->second;
}

struct pair read_const(const struct pair* p) {
    views *p;
    ensures result.second == p->second;
}

struct pair read_held(struct pair* p) {
    consumes before: held(p);
    produces after: held(p);
    ensures result.second == old(before.second);
} by {
    let {} = unfold(before);
    step_until(function.exit);
    let after = fold(held(p), { second: old(before.second) });
    close();
}
```

```expect
pass
```
