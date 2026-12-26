# Returning the right value does not establish the write

The implementation returns the previous value but leaves memory unchanged.
Its signature and return guarantee agree with the callback contract.

```c filename=wrong.c
int wrong(int* p, int x) { return *p; }
```

```click
verifying "wrong.c";

contract T Write<T: Copy>(T* p, T x) {
    owns *p;
    ensures result == old(*p);
    ensures *p == x;
}

int wrong(int* p, int x) {
    owns *p;
    ensures result == old(*p);
    ensures *p == old(*p);
}

theorem implementation() {
    ensures Write<int32>(&wrong) by {
        reveal(Write<int32>(&wrong));
        close();
    }
}
```

```expect
fail: could not establish
```
