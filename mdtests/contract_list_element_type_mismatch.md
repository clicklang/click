# A call map checks the element type even for an empty list

```c filename=accept.c
void accept(void);
void run(void) { accept(); }
```

```click
verifying "accept.c";

extern void accept() {
    let xs: List<int32>;
    ensures true;
}

void run() {
    ensures true;
} by {
    step(accept, { xs: List<uint64>::Nil });
}
```

```expect
fail: expected List<int32>, got List<uint64>
```
