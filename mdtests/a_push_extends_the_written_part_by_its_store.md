# A push extends the written part by its store

The body holds the first `len` elements written and the rest as
`uninitialized(...)`. The store and the new length move the boundary by one.

```c filename=a_push_extends_the_written_part_by_its_store.c
struct vec { int *data; int len; int cap; }; void push(struct vec *o, int x) { o->data[o->len] = x; o->len = o->len + 1; }
```

```click
verifying "a_push_extends_the_written_part_by_its_store.c";
resource v(o: struct vec*) { owns *o; owns o->data[0..o->len]; owns uninitialized(o->data[o->len..o->cap]); fact 0 <= o->len; fact o->len <= o->cap; fact o->cap <= 1000; fact separate(memory(*o), memory(o->data[0..o->cap])); }
void push(struct vec* o, int32 x) { owns v(o); requires o->len < o->cap; } by { unfold(v(o)); step(); step(); fold(v(o)); step_until(function.exit); close(); }
```

```expect
pass
```
