# A gap between two copies is not folded written

Nothing writes `o[4]`.

```c filename=a_gap_between_two_copies_is_not_folded_written.c
#include <string.h>
void f(unsigned char *o, unsigned char *s) { memcpy(o, s, 4); memcpy(o + 5, s + 5, 3); }
```

```click
verifying "a_gap_between_two_copies_is_not_folded_written.c";
resource by(o: uint8*, n: int32) { owns o[0..n]; }
void f(uint8* o, uint8* s) { consumes uninitialized(o[0..8]); views s[0..8]; produces by(o, 8); ensures 0 == 0; } by { step_until(function.exit); fold(by(o, 8)); close(); }
```

```expect
fail: a body that may hold unwritten bytes holds them as `uninitialized(...)`
```
