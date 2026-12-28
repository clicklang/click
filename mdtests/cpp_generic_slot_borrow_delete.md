# A borrowing destructor cannot delete the cell

Even opening the view gives the destructor no permission to delete.

```cpp filename=slot.cpp function=clear profile=normal_only templates=Loan<T>
template<class T> struct Cell { T value; };

template<class T> struct Loan {
    Cell<T>* p = nullptr;
    ~Loan() noexcept { delete p; }
};

void clear(Cell<int>* x) noexcept {
    Loan<int> slot;
    slot.p = x;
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

template<class T> Loan<T>::~Loan() {
    owns *this;
    requires this->p != 0;
    views buffer<T>(this->p);
} by {
    with(buffer<T>(this->p)) {
        step_until(function.exit);
        close();
    }
}

void clear(Cell<int>* x) {
    requires x != 0;
    views buffer<int>(x);
}
```

```expect
fail: cannot free a pointer that is not a live heap allocation
```
