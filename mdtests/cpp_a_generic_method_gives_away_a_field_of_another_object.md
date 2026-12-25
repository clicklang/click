# A generic method can give away a field of another object

`run` owns `*this` and `o`, two objects whose size depends on `T`. It gives
away `o`'s first field and keeps the rest of both.

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
template<class T> struct Box {
    T value;
    T other;
    void sink() noexcept { return; }
    void run(Box<T>& o) noexcept { o.sink(); return; }
};

int use(Box<int>& b, Box<int>& c) noexcept { b.run(c); return 1; }
```

```click
verifying "box.cpp";

template<class T> void Box<T>::sink() {
    consumes this->value;
}

template<class T> void Box<T>::run(Box<T>& o) {
    owns *this;
    consumes o;
    produces o.other;
}

int32 use(Box<int>& b, Box<int>& c) {
    owns b;
    consumes c;
    ensures result == 1;
}
```

```expect
pass
```
