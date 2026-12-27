# A store to a field of a template's type argument writes the whole field

A store of unknown size is not an eight-byte write. The refused
claim names a byte inside a field whose size Click does not know, which the
failure report spells as a byte offset from the field.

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
    requires 8u64 < sizeof(T);
    ensures this->value == v;
    ensures (&this->value as (uint8 *))[8] == old((&this->value as (uint8 *))[8]);
}
```

```expect
fail: the store to `this->value` may have written
```
