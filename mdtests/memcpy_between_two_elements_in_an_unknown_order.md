# memcpy between two elements in an unknown order

`i != j` does not say which element comes first, so the array cannot be split
around them. The two are separate, which is all the copy needs, and the array
comes back whole. The proof states that the copied element is written and that
the call left the others alone.

```c filename=copy.c
#include <string.h>
void f(unsigned char *a, int i, int j) { memcpy(a + i, a + j, 1); }
```

```click
import click::bytes;
import click::separation;

verifying "copy.c";

void f(uint8* a, int32 i, int32 j) {
    requires 0 <= i and i < 8;
    requires 0 <= j and j < 8;
    requires i != j;
    owns a[0..8];
    ensures a[i] == old(a[j]);
} by {
    apply(separation::separate_elements(a, i, j));
    apply(bytes::decode_unsigned(a + j));
    instantiate(forall (k: int32) { 0 <= k and k < 8 implies defined(a[k]) }, j);
    have defined(a[j]) by { close(); }
    step();
    apply(bytes::decode_unsigned(a + i));
    have a[i] == old(a[j]) by { close(); }
    have defined(a[i]) by { close(); }
    have forall (k: int32) { 0 <= k and k < 8 implies defined(a[k]) } by {
        intro() {
            intro() {
                if k == i {
                    close();
                } else {
                    instantiate(at(function.entry, forall (k: int32) { 0 <= k and k < 8 implies defined(a[k]) }), k);
                    have i != k by { close(); }
                    apply(separation::separate_elements(a, i, k));
                    have separate(statement(0).footprint, memory(a[k])) by { close(); }
                    close();
                }
            }
        }
    }
    step();
    close();
}
```

```expect
pass
```
