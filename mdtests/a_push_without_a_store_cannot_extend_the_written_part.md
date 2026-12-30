# A push without a store cannot extend the written part

The new length covers an element nothing wrote.

```c filename=a_push_without_a_store_cannot_extend_the_written_part.c
struct vec { int *data; int len; int cap; }; void push(struct vec *o, int x) { o->len = o->len + 1; }
```

```click
verifying "a_push_without_a_store_cannot_extend_the_written_part.c";
resource v(o: struct vec*) { owns *o; owns o->data[0..o->len]; owns uninitialized(o->data[o->len..o->cap]); fact 0 <= o->len; fact o->len <= o->cap; fact o->cap <= 1000; fact separate(memory(*o), memory(o->data[0..o->cap])); }
void push(struct vec* o, int32 x) { owns v(o); requires o->len < o->cap; } by { unfold(v(o)); step(); fold(v(o)); step_until(function.exit); close(); }
```

```expect
fail: this function has not initialized every byte
```
