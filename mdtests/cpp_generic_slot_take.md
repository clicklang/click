# Taking an owned pointer must clear the source before destruction

The method returns the right pointer but leaves it in the source slot.

```cpp filename=slot.cpp function=pop profile=normal_only templates=Owner<T>
template<class T> struct Cell { T value; };

template<class T> struct Owner {
    Owner() = default;
    Owner(const Owner&) = delete;
    Owner& operator=(const Owner&) = delete;
    Cell<T>* p = nullptr;
    Cell<T>* take() noexcept {
        Cell<T>* x = p;
        return x;
    }
};

Cell<int>* pop(Owner<int>& slot) noexcept { return slot.take(); }
```

```click
verifying "slot.cpp";

resource buffer<T>(p: Cell<T>*) {
    if p != 0 {
        owns allocation(p, sizeof(Cell<T>));
        owns *p;
    }
}

template<class T> Cell<T>* Owner<T>::take() {
    owns *this;
    consumes buffer<T>(this->p);
    produces buffer<T>(result);
    ensures result == old(this->p);
    ensures this->p == 0;
}

Cell<int>* pop(Owner<int>& slot) {
    owns slot;
    requires slot.p != 0;
    consumes buffer<int>(slot.p);
    produces buffer<int>(result);
    ensures result == old(slot.p);
}
```

```expect
fail: `ensures this->p == 0` failed
```
