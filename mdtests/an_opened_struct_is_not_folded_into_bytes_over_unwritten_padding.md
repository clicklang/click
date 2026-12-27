# An opened struct is not folded into bytes over unwritten padding

The same through a folded resource: opening `whole` says nothing about the padding.

```c filename=an_opened_struct_is_not_folded_into_bytes_over_unwritten_padding.c
struct P { char a; int b; };
void f(struct P *p) { }
```

```click
verifying "an_opened_struct_is_not_folded_into_bytes_over_unwritten_padding.c";
resource whole(p: struct P*) { owns *p; }
resource by(p: uint8*) { owns p[0..8]; }
resource byu(p: uint8*) { owns uninitialized(p[0..8]); }
void f(struct P* p) { consumes whole(p); produces by(p as (uint8 *)); ensures 0 == 0; } by { unfold(whole(p)); fold(by(p as (uint8 *))); step_until(function.exit); close(); }
```

```expect
fail: has not initialized every byte of it
```
