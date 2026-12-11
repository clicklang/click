# Readable bytes past the declared inline array

The byte view covers the backing allocation after an embedded header.

```c filename=payload.c
struct base { long tag; };
struct string_object {
    struct base base;
    long len;
    union { char in_place[1]; char *heap; } storage;
};

const char *data(const struct base *p) {
    return ((const struct string_object *)(const void *)p)->storage.in_place;
}
```
```click
verifying "payload.c";

const char *data(const struct base *p) {
    views (p as (const void *) as (const struct string_object *))->len;
    requires 0 <= (p as (const void *) as (const struct string_object *))->len;
    views (&(p as (const void *) as (const struct string_object *))->storage.in_place[0] as (const void *) as (const uint8 *))[0u64..((p as (const void *) as (const struct string_object *))->len as uint64)];
    ensures viewable((result as (const void *) as (const uint8 *))[0u64..((p as (const void *) as (const struct string_object *))->len as uint64)]);
}
```

```expect
pass
```
