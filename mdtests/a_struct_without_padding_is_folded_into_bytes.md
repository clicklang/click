# A struct without padding is folded into bytes

Every byte of this struct belongs to a field.

```c filename=a_struct_without_padding_is_folded_into_bytes.c
struct P { int a; int b; };
void f(struct P *p) { }
```

```click
verifying "a_struct_without_padding_is_folded_into_bytes.c";
resource whole(p: struct P*) { owns *p; }
resource by(p: uint8*) { owns p[0..8]; }
resource byu(p: uint8*) { owns uninitialized(p[0..8]); }
void f(struct P* p) { consumes whole(p); produces by(p as (uint8 *)); ensures 0 == 0; } by { unfold(whole(p)); fold(by(p as (uint8 *))); step_until(function.exit); close(); }
```

```expect
pass
```
