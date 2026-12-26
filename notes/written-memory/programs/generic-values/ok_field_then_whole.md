# x

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
template<class T> struct Box {
    T value;
    unsigned char c;
    int n;
    void lend() noexcept { return; }
    void touch() noexcept { return; }
    void both() noexcept { lend(); touch(); }
};

int use(Box<int>& b) noexcept { b.both(); return 1; }
```

```click
verifying "box.cpp";

template<class T> void Box<T>::lend() { owns this->value; }
template<class T> void Box<T>::touch() { owns *this; }
template<class T> void Box<T>::both() { owns *this; }

int32 use(Box<int>& b) { owns b; ensures result == 1; }
```

```expect
pass
```
