# A live C++ node leaks when a function without memory clauses throws

`f` owns and views nothing. Its throw leaves the node from `push` undeleted.

```cpp filename=leaks.cpp function=f profile=scalar_int32
struct Node {
    int value;
    Node* next;
};

Node* push(Node* head, int value) noexcept {
    Node* node = nullptr;
    node = new Node{value, head};
    return node;
}

void drop(Node* node) noexcept {
    delete node;
}

int f(int n) {
    Node* node = push(nullptr, n);
    if (n > 5) { throw 7; }
    drop(node);
    return 0;
}
```

```click
verifying "leaks.cpp";

Node* push(Node* head, int value) {
    ensures result != 0;
    ensures aligned(result, 8);
    produces allocation(result, sizeof(Node));
    produces *result;
    ensures result->value == value;
}

void drop(Node* node) {
    requires node != 0;
    consumes allocation(node, sizeof(Node));
    consumes *node;
}

int32 f(int32 n) throws int32 { ensures result == 0; exceptional ensures exception == 7; }
```

```expect
fail: live allocation
```
