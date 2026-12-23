# A template's code cannot step over its type argument

`p + 1` moves by `sizeof(T)`, which the one check of `Box<T>::next` does not
know.

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
template<class T> struct Box {
    T* p;
    T* next() const noexcept { return p + 1; }
};

int* use(const Box<int>& b) noexcept { return b.next(); }
```

```click
verifying "box.cpp";

template<class T> T* Box<T>::next() const {
    views *this;
    requires aligned(this->p, 8);
    ensures aligned(result, 8);
}

int32* use(const Box<int>& b) {
    views b;
    requires aligned(b.p, 8);
    ensures aligned(result, 8);
}
```

```expect
fail: C++ pointer arithmetic over a template's type argument has no known step
```
