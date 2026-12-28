# A C++ `new` node is not compared with an unknown pointer

As for `malloc`: `q` may be a pointer kept from a deleted node.

```cpp filename=node.cpp function=f profile=normal_only
struct Node {
    int value;
    Node* next;
};

int f(Node* q) noexcept {
    Node* n = nullptr;
    n = new Node{1, nullptr};
    int r = 0;
    if (q == n) {
        r = 1;
    }
    delete n;
    return r;
}
```

```click
verifying "node.cpp";

int f(Node* q) {
    ensures result == 0 or result == 1;
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
