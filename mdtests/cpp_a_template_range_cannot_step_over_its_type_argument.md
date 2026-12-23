# A range in a template's contract cannot step over its type argument

The range twin of `cpp_a_template_contract_cannot_step_over_its_type_argument`:
one `T` does not contain 8 bytes when `T` is `int`.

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
    ensures contains(memory(this->data[0..1]), memory((this->data as (uint8 *))[0..8]));
}

int use(const Cell<int>& c) {
    views c;
    ensures result == result;
}
```

```expect
fail: a pointer to the type parameter `T` has no known step
```
