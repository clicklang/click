# a field of a later struct array element is owned alone

`o->v[1].k` steps from `o->v` to its second element. The clause holds a cell
after that address in the same object, so the step stays inside the object.

```c filename=t.c
struct in { int a[3]; int k; };
struct out { struct in v[2]; int t; };
void set(struct out *o) { o->v[1].k = 6; }
int use(struct out *o) { set(o); return o->v[1].k; }
```

```click
verifying "t.c";

void set(struct out* o) {
    owns o->v[1].k;
    ensures o->v[1].k == 6;
}

int32 use(struct out* o) {
    owns *o;
    ensures result == 6;
}
```

```expect
pass
```
