# A callback may hand back memory its contract keeps

Memory, abstract resources and folded resources over memory may be given up
without notice, as at a function's own exit. `release` frees what it takes.

```c filename=example.c
#include <stdlib.h>
int32 cell_kept(int32 *o) { return 0; }
int32 folded_kept(int32 *o) { return 0; }
int32 folded_unnamed(int32 *o) { return 0; }
int32 token_kept(int32 *o) { return 0; }
int32 release(int32 *o) { free(o); return 0; }
```

```click
resource cell(o: int32*) { owns o[0..1]; }
abstract resource tag(o: int32*);

verifying "example.c";

contract int32 TakesCell(int32* o) { consumes o[0..1]; }
contract int32 TakesFolded(int32* o) { consumes cell(o); ensures result == 0; }
contract int32 TakesTag(int32* o) { consumes tag(o); }
contract int32 Frees(int32* p) { consumes allocation(p, 4); consumes p[0..1]; }

int32 cell_kept(int32* o) { owns o[0..1]; }
int32 folded_kept(int32* o) { owns cell(o); ensures result == 0; }
int32 folded_unnamed(int32* o) { ensures result == 0; }
int32 token_kept(int32* o) { owns tag(o); }
int32 release(int32* o) { consumes allocation(o, 4); consumes o[0..1]; }

theorem cell_kept_is_takescell() {
    ensures TakesCell(&cell_kept) by { reveal(TakesCell(&cell_kept)); close(); }
}
theorem folded_kept_is_takesfolded() {
    ensures TakesFolded(&folded_kept) by { reveal(TakesFolded(&folded_kept)); close(); }
}
theorem unnamed() {
    ensures TakesFolded(&folded_unnamed) by { reveal(TakesFolded(&folded_unnamed)); close(); }
}
theorem token_kept_is_takestag() {
    ensures TakesTag(&token_kept) by { reveal(TakesTag(&token_kept)); close(); }
}
theorem release_is_frees() {
    ensures Frees(&release) by { reveal(Frees(&release)); close(); }
}
```

```expect
pass
```
