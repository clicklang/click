# An unknown guard cannot select a pointer

The false branch can return null even when the parent is non-null.

```c filename=pointer_conditional_missing_guard.c
struct node { int key; };
void test(unsigned long tag, struct node *parent) {}
```

```click
verifying "pointer_conditional_missing_guard.c";

void test(uint64 tag, struct node* parent) {
    ensures parent == (if tag == 0 { parent } else { 0 });
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail: unclosed goal
```
