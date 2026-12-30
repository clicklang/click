# The nested C++ ticket keeps its element type

Opening a cell at `int` exposes a signed ticket. Returning an unsigned
ticket would change the permission even though both words fit the cell.

```cpp filename=cell.cpp function=read_cell profile=normal_only
int read_cell(int* p) noexcept { return *p; }
```

```click
verifying "cell.cpp";

abstract resource ticket<A>();
resource cell<T>(p: T*) {
    owns *p;
    owns ticket<Option<T>>();
}

int read_cell(int* p) {
    consumes cell<int>(p);
    produces *p;
    produces ticket<Option<uint32>>();
} by {
    unfold(cell<int32>(p));
    step();
}
```

```expect
fail: missing resource fact `owns ticket<Option<unsigned int>>()`
```
