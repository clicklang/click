# x

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
template<class T> struct Box {
    T value;
    unsigned char c;
    int n;
    void un() noexcept { return; }
    void mid() noexcept { un(); }
    void lend() noexcept { return; }
    void both() noexcept { mid(); lend(); }
};

int use(Box<int>& b) noexcept { b.both(); return 1; }
```

```click
verifying "box.cpp";

template<class T> void Box<T>::un() { consumes this->value; produces uninitialized(this->value); }
template<class T> void Box<T>::mid() { owns this->value; }
template<class T> void Box<T>::lend() { owns this->value; }
template<class T> void Box<T>::both() { owns this->value; }

int32 use(Box<int>& b) { owns b; ensures result == 1; }
```

```expect
pass
```
