# A rewrite moves an offset pointer with its base

`rewrite(a, p->data)` replaces `a` in `a[2]` too, so the goal becomes the
separation stated of `p->data[2]`.

```c filename=a_rewrite_moves_an_offset_pointer_with_its_base.c
struct buffer { int *data; int len; };
void f(struct buffer *p, int *a, int *b) { }
```

```click
verifying "a_rewrite_moves_an_offset_pointer_with_its_base.c";

void f(struct buffer* p, int32* a, int32* b) {
    owns *p;
    owns b[0..1];
    owns a[2..3];
    requires a == p->data;
    requires separate(memory(b[0]), memory(p->data[2]));
} by {
    have separate(memory(b[0]), memory(a[2])) by {
        rewrite(a, p->data);
        close();
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
