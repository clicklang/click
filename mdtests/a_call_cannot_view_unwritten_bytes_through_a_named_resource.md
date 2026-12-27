# A call cannot view unwritten bytes through a named resource

`run` writes one byte of `tmp` and lends four through `text`, which owns them
with a plain clause. Assembling the view is a fold, so every byte must be
written.

```c filename=a_call_cannot_view_unwritten_bytes_through_a_named_resource.c
int fourth(const unsigned char *s) { return s[3]; }
int run(void) { unsigned char tmp[12]; tmp[0] = 0; return fourth(tmp); }
```

```click
verifying "a_call_cannot_view_unwritten_bytes_through_a_named_resource.c";
resource text(p: const uint8*, length: uint64) { owns p[0..length + 1u64]; }
int32 fourth(const uint8* s) { views text(s, 3u64); ensures 0 == 0; }
int32 run() { ensures 0 == 0; }
```

```expect
fail: cannot supply `views text(&tmp, 3u64)` at this call
```
