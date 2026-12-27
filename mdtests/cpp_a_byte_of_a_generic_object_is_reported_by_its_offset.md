# A byte of an object whose layout depends on a type argument

`Cell<T>` has no field at a known byte, so the failure report names the byte
by its offset in the object.

```cpp filename=cell.cpp function=use profile=normal_only templates=Cell<T>
template<class T> class Cell {
    T value;

public:
    void set(T v) noexcept { value = v; }
};

void use(Cell<int>& c, int x) noexcept { c.set(x); }
```

```click
verifying "cell.cpp";

template<class T> void Cell<T>::set(T v) {
    owns *this;
    ensures this->value == v;
    ensures (this as (uint8 *))[0] == old((this as (uint8 *))[0]);
}
```

```expect
fail: the store to `this->value` may have written
```
