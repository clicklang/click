# Fields written side by side are folded as bytes

The two stores write all eight bytes of a struct without padding.

```c filename=fields_written_side_by_side_are_folded_as_bytes.c
struct P { int a; int b; };
void f(struct P *p) { p->a = 1; p->b = 2; }
```

```click
verifying "fields_written_side_by_side_are_folded_as_bytes.c";
resource bytes(p: uint8*) { owns p[0..8]; }
void f(struct P* p) { consumes uninitialized(*p); produces bytes(p as (uint8 *)); ensures 0 == 0; } by { step_until(function.exit); fold(bytes(p as (uint8 *))); close(); }
```

```expect
pass
```
