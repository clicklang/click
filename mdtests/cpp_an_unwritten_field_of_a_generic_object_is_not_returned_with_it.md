# An unwritten field of a generic object is not returned with it

`lend` gives `value` back written. `un` then leaves it unwritten, so `both` cannot
return the whole object as written.

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
template<class T> struct Box {
    T value;
    unsigned char c;
    int n;
    void un() noexcept { return; }
    void lend() noexcept { return; }
    void both() noexcept { lend(); un(); }
};

int use(Box<int>& b) noexcept { b.both(); return 1; }
```

```click
verifying "box.cpp";

template<class T> void Box<T>::un() { consumes this->value; produces uninitialized(this->value); }
template<class T> void Box<T>::lend() { owns this->value; }
template<class T> void Box<T>::both() { owns *this; }

int32 use(Box<int>& b) { owns b; ensures result == 1; }
```

```expect
fail: as initialized memory, but has not initialized every byte of it
```
