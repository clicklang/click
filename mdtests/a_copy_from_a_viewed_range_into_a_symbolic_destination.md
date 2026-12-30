# A copy from a viewed range into a symbolic destination

The caller's view says every byte of `s` is written, although `b` may not be and
neither the size nor the offset is a constant.

```c filename=copy.c
#include <string.h>
void f(char *b, const char *s, int pos, int size, int n) { memcpy(b + pos, s, size); }
```

```click
import click::bytes;
import click::integer;

verifying "copy.c";

void f(char *b, const char *s, int32 pos, int32 size, int32 n) {
    requires b != 0 and s != 0;
    requires 0 <= pos and pos < n;
    requires 0 < size;
    requires to_integer(size as uint64) <= to_integer((n as uint64) - (pos as uint64));
    owns uninitialized(b[0..n]);
    views s[0..size];
} by {
    have forall (k: uint64) { 0u64 <= k and k < (size as uint64) implies defined((s as (uint8*))[k]) } by {
        intro() {
            intro() {
                have to_integer(k) < to_integer(size) by { close(); }
                have to_integer(k as int32) == to_integer(k) by { close(); }
                have 0 <= (k as int32) and (k as int32) < size by { close(); }
                instantiate(forall (j: int32) { 0 <= j and j < size implies defined(s[j]) }, k as int32);
                have k == ((k as int32) as uint64) by { close(); }
                have s + k == s + ((k as int32) as uint64) by { rewrite(((k as int32) as uint64), k); close(); }
                apply(integer::pointer_add_int32(s, k as int32));
                have defined(s[k]) by { close(); }
                apply(bytes::defined_signed(s + k));
                instantiate(forall (j: uint64) { 0u64 <= j and j < 1u64 implies defined(((s + k) as (uint8*))[j]) }, 0u64);
                close();
            }
        }
    }
    step();
    apply(bytes::copied_bytes((b + pos) as (uint8*), old(s as (uint8*)), size as uint64));
    step();
    close();
}
```

```expect
pass
```
