# An unwritten field of a generic object is not lent with it

`un` may leave `value` unwritten. The size of the object depends on `T`, but each
field of it is still written or not by itself, so `both` cannot lend it whole.

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
template<class T> struct Box {
    T value;
    unsigned char c;
    int n;
    void un() noexcept { return; }
    void touch() noexcept { return; }
    void both() noexcept { un(); touch(); }
};

int use(Box<int>& b) noexcept { b.both(); return 1; }
```

```click
verifying "box.cpp";

template<class T> void Box<T>::un() { consumes this->value; produces uninitialized(this->value); }
template<class T> void Box<T>::touch() { owns *this; }
template<class T> void Box<T>::both() { owns *this; }

int32 use(Box<int>& b) { owns b; ensures result == 1; }
```

```expect
fail: holds its range as initialized
```
