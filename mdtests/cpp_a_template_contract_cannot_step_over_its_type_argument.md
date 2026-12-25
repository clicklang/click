# A template's contract cannot step over its type argument

`Cell<T>::one` is verified once, for every `T`, and `data + 1` is
`sizeof(T)` bytes past `data`. Taking `T` as 8 bytes would prove 8 for the
`int` cells of `use`, where it is 4.

```cpp filename=cell.cpp function=use profile=normal_only templates=Cell<T>
template<class T> struct Cell {
    T* data;
    int one() const noexcept { return 1; }
};

int use(const Cell<int>& c) noexcept { return c.one(); }
```

```click
verifying "cell.cpp";

template<class T> int Cell<T>::one() const {
    views *this;
    ensures address(this->data + 1) == address(this->data) + 8u64;
}

int use(const Cell<int>& c) {
    views c;
    ensures address(c.data + 1) == address(c.data) + 8u64;
}
```

```expect
fail: a pointer to the type parameter `T` has no known step
```
