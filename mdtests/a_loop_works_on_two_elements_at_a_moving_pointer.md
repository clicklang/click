# A loop works on two elements at a moving pointer

Each pass hands `p[i..i + 2]` to a call and gets it back written. The range is then held in
three pieces, one of them under the name `p + i`. They still show every byte of `p[0..12]`
written, so the next pass and the code after the loop read it.

```c filename=a_loop_works_on_two_elements_at_a_moving_pointer.c
#include <string.h>
void lend(unsigned char *p, int n);
int look(const unsigned char *p, int n);
int copies(unsigned char *p, const unsigned char *q) { int i = 0; while (i < 3) { memcpy(p + i, q + i, 2); i = i + 1; } return p[0]; }
int sets(unsigned char *p) { int i = 0; while (i < 3) { memset(p + i, 0, 2); i = i + 1; } return p[4]; }
int lends(unsigned char *p, int n) { int i = 0; while (i < 3) { lend(p + n, 2); i = i + 1; } return p[n]; }
int looks(unsigned char *p) { int i = 0; while (i < 3) { look(p + i, 2); i = i + 1; } return p[0]; }
```

```click
import click::bytes;

verifying "a_loop_works_on_two_elements_at_a_moving_pointer.c";
extern void lend(uint8* p, int32 n) { requires 0 <= n; owns p[0..n]; }
extern int32 look(const uint8* p, int32 n) { requires 0 <= n; views p[0..n]; }
int32 copies(uint8* p, const uint8* q) { owns p[0..12]; views q[0..12]; } by { step(); step(); loop {
    decreases 3 - i;
    invariant 0 <= i and i <= 3;
    invariant forall (k: int32) { 0 <= k and k < 12 implies defined(q[k]) };
    maintain by {
        have 0 <= i and i < 12 by { close(); }
        have 0 <= to_integer(i + 1) and to_integer(i + 1) < 12 by { close(); }
        instantiate(forall (k: int32) { 0 <= k and k < 12 implies defined(q[k]) }, i);
        instantiate(forall (k: int32) { 0 <= k and k < 12 implies defined(q[k]) }, i + 1);
        have defined(q[i]) by { close(); }
        have defined(q[i + 1]) by { close(); }
        step();
        have forall (k: int32) { 0 <= k and k < 12 implies defined(q[k]) } by {
            intro() {
                intro() {
                    have 0 <= k and k < 12 by { close(); }
                    instantiate(at(loop(0).head, forall (k: int32) { 0 <= k and k < 12 implies defined(q[k]) }), k);
                    apply(click::separation::contains_element(q, 0, 12, k));
                    have separate(statement(1).statement(0).footprint, memory(q[k])) by {
                        close();
                    }
                    close();
                }
            }
        }
        have at(loop(0).head, defined((q + i)[1])) by {
            have at(loop(0).head, q + (i + 1)) == at(loop(0).head, (q + i) + 1) by { close(); }
            close();
        }
        apply(bytes::copied_byte(p + i, at(call(memcpy, 0).entry, q + i), 2u64, 0u64));
        apply(bytes::copied_byte(p + i, at(call(memcpy, 0).entry, q + i), 2u64, 1u64));
        have defined((p + i)[0]) by { close(); }
        have defined((p + i)[1]) by { close(); }
        have forall (k: uint64) { 0u64 <= k and k < 2u64 implies defined((p + i)[k]) } by { close(); }
        have defined(p[i]) by { close(); }
        have p + (i + 1) == (p + i) + 1 by { close(); }
        have defined(p[i + 1]) by { close(); }
        have to_integer(i + 1) == to_integer(i) + 1 by { close(); }
        have to_integer(i + 2) == to_integer(i) + 2 by { close(); }
        have forall (k: int32) { i <= k and k < (i + 2 : int32) implies defined(p[k]) } by {
            intro() {
                intro() {
                    if k == i { close(); } else { have k == (i + 1 : int32) by { close(); } have p + k == p + (i + 1) by { close(); } close(); }
                }
            }
        }
        step();
        have forall (k: int32) { at(loop(0).head, i) <= k and k < (at(loop(0).head, i) + 2 : int32) implies defined(p[k]) } by {
            intro() {
                intro() {
                    have 0 <= k and k < 12 by { close(); }
                    instantiate(at(statement(1).statement(0).exit, forall (k: int32) { at(loop(0).head, i) <= k and k < (at(loop(0).head, i) + 2 : int32) implies defined(p[k]) }), k);
                    close();
                }
            }
        }
    }
} step_until(function.exit); close(); }
int32 sets(uint8* p) { owns p[0..12]; } by { step(); step(); loop { decreases 3 - i; invariant 0 <= i and i <= 3; owns p[0..12]; } step_until(function.exit); close(); }
int32 lends(uint8* p, int32 n) { requires 0 <= n and n <= 10; owns p[0..12]; } by { step(); step(); loop { decreases 3 - i; invariant 0 <= i and i <= 3; } step_until(function.exit); close(); }
int32 looks(uint8* p) { owns p[0..12]; } by { step(); step(); loop { decreases 3 - i; invariant 0 <= i and i <= 3; } step_until(function.exit); close(); }
```

```expect
pass
```
