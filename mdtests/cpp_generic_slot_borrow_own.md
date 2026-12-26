# A borrowed pointer cannot return ownership

Taking a pointer out of a borrowing slot preserves the caller’s ownership.

```cpp filename=slot.cpp function=pop profile=normal_only templates=Loan<T>
template<class T> struct Cell { T value; };

template<class T> struct Loan {
    Cell<T>* p = nullptr;
    Cell<T>* take() noexcept {
        Cell<T>* x = p;
        p = nullptr;
        return x;
    }
};

Cell<int>* pop(Loan<int>& slot) noexcept { return slot.take(); }
```

```click
verifying "slot.cpp";

resource buffer<T>(p: Cell<T>*) {
    if p != 0 {
        owns allocation(p, sizeof(Cell<T>));
        owns *p;
    }
}

template<class T> Cell<T>* Loan<T>::take() {
    owns *this;
    views buffer<T>(this->p);
    requires this->p != 0;
    produces buffer<T>(result);
    ensures result == old(this->p);
    ensures this->p == 0;
}

Cell<int>* pop(Loan<int>& slot) {
    owns slot;
    requires slot.p != 0;
    consumes buffer<int>(slot.p);
    produces buffer<int>(result);
    ensures result == old(slot.p);
}
```

```expect
fail: missing resource fact `owns buffer<T>(old(this->p))`
```
