# The selected method cannot write through a view

Both the logical instance and the callback contract are available.
The caller still needs exclusive access to the cell.

```c filename=view.c
void dispatch(void (*method)(int*, int), int* p, int x) { method(p, x); }
```

```click
verifying "view.c";

bound Update<T> { function next(x: T) -> T; }
function identity(x: int32) -> int32 { x }
instance Update<int32> { function next = identity; }

contract void Write<T: Update>(T* p, T x) {
    owns *p;
    ensures *p == Update::next<T>(x);
}

void dispatch(void (*method)(int*, int), int* p, int x) {
    requires Write<int>(method);
    views *p;
}
```

```expect
fail: write ownership required
```
