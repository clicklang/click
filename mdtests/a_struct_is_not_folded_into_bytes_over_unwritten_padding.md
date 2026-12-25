# A struct is not folded into bytes over unwritten padding

`*p` claims the fields of `struct P`, not the three bytes between them. `by` claims every
byte, so whoever opened it could read them.

```c filename=a_struct_is_not_folded_into_bytes_over_unwritten_padding.c
struct P { char a; int b; };
void f(struct P *p) { }
```

```click
verifying "a_struct_is_not_folded_into_bytes_over_unwritten_padding.c";
resource whole(p: struct P*) { owns *p; }
resource by(p: uint8*) { owns p[0..8]; }
resource byu(p: uint8*) { owns uninitialized(p[0..8]); }
void f(struct P* p) { consumes *p; produces by(p as (uint8 *)); ensures 0 == 0; } by { fold(by(p as (uint8 *))); step_until(function.exit); close(); }
```

```expect
fail: has not initialized every byte of it
```
