# An owner cannot give the caller a second copy of the buffer

The insert contract promises the same buffer to the slot and the caller.

```cpp filename=slot.cpp function=put profile=normal_only templates=Owner<T>
template<class T> struct Cell { T value; };

template<class T> struct Owner {
    Owner() = default;
    Owner(const Owner&) = delete;
    Owner& operator=(const Owner&) = delete;
    Cell<T>* p = nullptr;
    void insert(Cell<T>* x) noexcept { p = x; }
};

void put(Owner<int>& slot, Cell<int>* x) noexcept { slot.insert(x); }
```

```click
verifying "slot.cpp";

resource buffer<T>(p: Cell<T>*) {
    if p != 0 {
        owns allocation(p, sizeof(Cell<T>));
        owns *p;
    }
}

template<class T> void Owner<T>::insert(Cell<T>* x) {
    owns *this;
    requires this->p == 0;
    consumes buffer<T>(x);
    produces buffer<T>(this->p);
    requires x != 0;
    produces buffer<T>(old(x));
    ensures this->p == x;
}

void put(Owner<int>& slot, Cell<int>* x) {
    owns slot;
    requires slot.p == 0;
    requires x != 0;
    consumes buffer<int>(x);
    produces buffer<int>(slot.p);
    ensures slot.p == x;
}
```

```expect
fail: must return `buffer<T>(old(x))`
```
