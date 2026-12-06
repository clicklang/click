# An exact read of a generic field is its value

`exact(place)` names a read by the program point in scope. A field of a
class template instance's type parameter is such a place: `Box<T>::peek`
returns `this->head->value`, a `T` read through the head node, and its
proof relates the exact read at entry to the ordinary one. The field's
offset in `Node<T>` is a layout term, `offsetof(Node<T>, value)`, so the
read is named by the field and not by its bytes.

```cpp filename=box.cpp function=use profile=normal_only templates=Box<T>
template<class T> struct Node {
    T value;
    Node* next;
};

template<class T> class Box {
    Node<T>* head = nullptr;

public:
    T peek() noexcept { Node<T>* n = head; return n->value; }
};

int use(Box<int>& b) noexcept {
    return b.peek();
}
```

```click
verifying "box.cpp";

template<class T> T Box<T>::peek() {
    owns *this;
    owns *this->head;
    ensures result == old(exact(this->head->value));
} by {
    step_until(function.exit);
    have old(exact(this->head->value)) == this->head->value by close();
    close();
}
```

```expect
pass
```
