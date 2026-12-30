# memset leaves its bytes written for a fold

`by` promises eight written bytes. `memset` takes them unwritten and hands them
back written, so the fold needs no fact about them.

```c filename=memset_leaves_its_bytes_written_for_a_fold.c
#include <string.h>
void f(unsigned char *o) { memset(o, 0, 8); }
```

```click
verifying "memset_leaves_its_bytes_written_for_a_fold.c";
resource by(o: uint8*, n: int32) { owns o[0..n]; }
void f(uint8* o) { consumes uninitialized(o[0..8]); produces by(o, 8); ensures 0 == 0; } by { step_until(function.exit); fold(by(o, 8)); close(); }
```

```expect
pass
```
