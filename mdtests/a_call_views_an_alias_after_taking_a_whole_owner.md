# A call views an alias after taking a whole owner

`copy` takes all of `next[0..n]`, which `grow` owns as one range, and views a
prefix of `o->data`, which `grow` names `old`. Taking the first range leaves the
second reachable through its alias.

```c filename=a_call_views_an_alias_after_taking_a_whole_owner.c
struct buffer { int len; int cap; int *data; };
void copy(int *dst, int *src, int len, int cap);
void grow(struct buffer *o, int *next, int n) {
    int *old;
    old = o->data;
    copy(next, old, o->len, n);
}
```

```click
verifying "a_call_views_an_alias_after_taking_a_whole_owner.c";

extern void copy(int32* dst, int32* src, int32 len, int32 cap) {
    requires 0 <= len;
    requires len <= cap;
    owns dst[0..cap];
    views src[0..len];
}

void grow(struct buffer* o, int32* next, int32 n) {
    requires 0 <= o->len;
    requires o->len <= o->cap;
    requires o->cap <= n;
    owns *o;
    owns o->data[0..o->len];
    owns o->data[o->len..o->cap];
    owns next[0..n];
} by {
    step_until(function.exit);
    close();
}
```

```expect
pass
```
