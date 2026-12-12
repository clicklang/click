# Select a field through a helper's struct pointer result

```c filename=call_field.c
struct object { int kind; };
struct string_object { struct object base; long len; };

static inline const struct string_object *as_text(const struct object *obj) {
    return (const void *)obj;
}

long read_length(const struct object *obj) {
    return as_text(obj)->len;
}
```

```click
verifying "call_field.c";

int64 read_length(const struct object *obj) {
    views (obj as (void *) as (struct string_object *))->len;
    ensures result == (obj as (void *) as (struct string_object *))->len;
}
```

```expect
pass
```
