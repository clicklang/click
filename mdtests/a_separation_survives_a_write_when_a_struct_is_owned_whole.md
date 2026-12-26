# A separation survives a write when a struct is owned whole

`vec` owns its struct with one clause, `owns *p`, and reads its extent from the
second field. A store to another cell cannot change that field, so the
separation still holds of the resource after it.

```c filename=a_separation_survives_a_write_when_a_struct_is_owned_whole.c
struct h { int cap; int len; };
void f(struct h *p, int *d, int *q, int *z) { *q = 1; }
```

```click
verifying "a_separation_survives_a_write_when_a_struct_is_owned_whole.c";
resource vec(p: struct h*, d: int32*) { owns *p; owns d[0..p->len]; }
void f(struct h* p, int32* d, int32* q, int32* z) {
    owns vec(p, d);
    owns *q;
    requires separate(vec(p, d), memory(*z));
    ensures separate(vec(p, d), memory(*z));
} by { step_until(function.exit); close(); }
```

```expect
pass
```
