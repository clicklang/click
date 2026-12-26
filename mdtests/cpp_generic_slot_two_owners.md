# Two owners cannot both delete the same cell

Both slots contain the same pointer. Cleanup runs in reverse order.
After the second owner spends the buffer, the first destructor lacks it.

```cpp filename=slot.cpp function=twice profile=normal_only templates=Owner<T>
template<class T> struct Cell { T value; };

template<class T> struct Owner {
    Owner() = default;
    Owner(const Owner&) = delete;
    Owner& operator=(const Owner&) = delete;
    Cell<T>* p = nullptr;
    void insert(Cell<T>* x) noexcept { p = x; }
    ~Owner() noexcept { delete p; }
};

void twice(Cell<int>* x) noexcept {
    Owner<int> first;
    Owner<int> second;
    first.insert(x);
    second.insert(x);
    return;
}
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
    ensures this->p == x;
}

template<class T> Owner<T>::~Owner() {
    owns *this;
    consumes buffer<T>(this->p);
} by {
    if this->p != 0 {
        unfold(buffer<T>(this->p));
        step_until(function.exit);
        close();
    } else {
        unfold(buffer<T>(this->p));
        step_until(function.exit);
        close();
    }
}

void twice(Cell<int>* x) {
    requires x != 0;
    consumes buffer<int>(x);
}
```

```expect
fail: missing resource fact `owns buffer<int>(at(
```
