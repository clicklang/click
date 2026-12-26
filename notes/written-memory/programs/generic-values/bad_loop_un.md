# x

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
template<class T> struct Box {
    T value;
    unsigned char c;
    int n;
    void un() noexcept { return; }
    void lend() noexcept { return; }
    void both() noexcept { int i = 0; while (i < 2) { lend(); un(); i = i + 1; } }
};

int use(Box<int>& b) noexcept { b.both(); return 1; }
```

```click
verifying "box.cpp";

template<class T> void Box<T>::un() { consumes this->value; produces uninitialized(this->value); }
template<class T> void Box<T>::lend() { owns this->value; }
template<class T> void Box<T>::both() { owns *this; } by { step(); loop { owns *this; invariant 0 <= i and i <= 2; decreases 2 - i; } step_until(function.exit); close(); }

int32 use(Box<int>& b) { owns b; ensures result == 1; }
```

```expect
pass
```
