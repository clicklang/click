# A C++ class template transfers a permission for a nested Click type

The method opens its cell once at an abstract element type. Its caller
uses the compiler's `Cell<int>` and asks for the permission at
`Option<int32>`. Both paths must select the same instance.

```cpp filename=nested.cpp function=read_cell profile=normal_only templates=Cell<T>
template<class T> struct Cell {
    T value;
    T read() noexcept { return value; }
};

int read_cell(Cell<int>& cell) noexcept { return cell.read(); }
```

```click
verifying "nested.cpp";

abstract resource ticket<A>();
resource slot<T>(p: Cell<T>*) {
    owns *p;
    owns ticket<Option<T>>();
}

template<class T> T Cell<T>::read() {
    consumes slot<T>(this);
    produces *this;
    produces ticket<Option<T>>();
    ensures result == this->value;
} by {
    unfold(slot<T>(this));
    step();
    close();
}

int read_cell(Cell<int>& cell) {
    consumes slot<int32>(&cell);
    produces cell;
    produces ticket<Option<int32>>();
    ensures result == cell.value;
}
```

```expect
pass
```
