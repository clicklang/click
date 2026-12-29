# Owning and borrowing a pointer in C++ class templates

A null pointer means the slot is empty. The same `buffer<T>` describes a
heap cell for both classes. `Owner<T>` takes ownership on insertion and
returns it on take. In `transfer`, the destination deletes the cell and
the empty source also runs its destructor. `release` checks the same
contract at the smaller layout of `Cell<unsigned char>`.

`Loan<T>` only views the cell. In `fresh`, the caller allocates a cell,
lends it to `leave` and gets its original value back after the borrowing
slot has gone out of scope. Only the caller deletes the cell.
`read_and_delete` also exercises taking the pointer out before cleanup.

```cpp filename=slot.cpp function=round_trip;release;borrow;read_and_delete;transfer;leave;fresh profile=normal_only templates=Owner<T>;Loan<T>
template<class T> struct Cell { T value; };

template<class T> struct Owner {
    Owner() = default;
    Owner(const Owner&) = delete;
    Owner& operator=(const Owner&) = delete;
    Cell<T>* p = nullptr;
    void insert(Cell<T>* x) noexcept { p = x; }
    Cell<T>* take() noexcept {
        Cell<T>* x = p;
        p = nullptr;
        return x;
    }
    ~Owner() noexcept { delete p; }
};

template<class T> struct Loan {
    Cell<T>* p = nullptr;
    void insert(Cell<T>* x) noexcept { p = x; }
    Cell<T>* take() noexcept {
        Cell<T>* x = p;
        p = nullptr;
        return x;
    }
    ~Loan() noexcept { p = nullptr; }
};

void leave(Cell<int>* x) noexcept {
    Loan<int> slot;
    slot.insert(x);
    return;
}

int read_and_delete(Cell<int>* x) noexcept {
    Loan<int> slot;
    slot.insert(x);
    Cell<int>* out = slot.take();
    int value = out->value;
    delete x;
    return value;
}

int fresh(int value) noexcept {
    Cell<int>* x = nullptr;
    x = new Cell<int>{value};
    leave(x);
    int out = x->value;
    delete x;
    return out;
}

void transfer(Cell<int>* x) noexcept {
    Owner<int> source;
    Owner<int> target;
    source.insert(x);
    Cell<int>* moved = source.take();
    target.insert(moved);
    return;
}

Cell<int>* round_trip(Cell<int>* x) noexcept {
    Owner<int> slot;
    slot.insert(x);
    return slot.take();
}

void release(Cell<unsigned char>* x) noexcept {
    Owner<unsigned char> slot;
    slot.insert(x);
    return;
}

Cell<int>* borrow(Cell<int>* x) noexcept {
    Loan<int> slot;
    slot.insert(x);
    return slot.take();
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

template<class T> Cell<T>* Owner<T>::take() {
    owns *this;
    consumes buffer<T>(this->p);
    produces buffer<T>(result);
    ensures result == old(this->p);
    ensures this->p == 0;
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

template<class T> void Loan<T>::insert(Cell<T>* x) {
    owns *this;
    requires this->p == 0;
    views buffer<T>(x);
    ensures this->p == x;
}

template<class T> Cell<T>* Loan<T>::take() {
    owns *this;
    views buffer<T>(this->p);
    ensures result == old(this->p);
    ensures this->p == 0;
}

template<class T> Loan<T>::~Loan() {
    owns *this;
    ensures this->p == 0;
}

int fresh(int value) {
    ensures result == value;
} by {
    step_until(call(leave, 0).entry);
    fold(buffer<int>(x));
    step();
    unfold(buffer<int>(x));
    step_until(function.exit);
    close();
}

void leave(Cell<int>* x) {
    views buffer<int>(x);
}

int read_and_delete(Cell<int>* x) {
    requires x != 0;
    consumes buffer<int>(x);
    ensures result == old(x->value);
} by {
    step_until(region(8).entry);
    unfold(buffer<int>(x));
    step_until(function.exit);
    close();
}

void transfer(Cell<int>* x) {
    consumes buffer<int>(x);
}

Cell<int>* round_trip(Cell<int>* x) {
    consumes buffer<int>(x);
    produces buffer<int>(result);
    ensures result == x;
}

void release(Cell<unsigned char>* x) {
    consumes buffer<unsigned char>(x);
}

Cell<int>* borrow(Cell<int>* x) {
    views buffer<int>(x);
    ensures result == x;
}
```

```expect
pass
```
