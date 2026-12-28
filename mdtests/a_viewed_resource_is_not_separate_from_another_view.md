# A viewed resource is not separate from another view

Both are only viewed, so `p` and `q` may be the same byte, and `run` may return 1.

```c filename=a_viewed_resource_is_not_separate_from_another_view.c
int run(const unsigned char *p, const unsigned char *q) { return p == q; }
```

```click
verifying "a_viewed_resource_is_not_separate_from_another_view.c";
resource cell(p: const uint8*) { owns p[0..1]; }
int32 run(const uint8* p, const uint8* q) {
    views cell(p);
    views q[0..1];
} by {
    have separate(cell(p), memory(q[0..1])) by close();
    step();
    close();
}
```

```expect
fail: could not establish `separate(cell(p), memory(q[0..1]))`
```
