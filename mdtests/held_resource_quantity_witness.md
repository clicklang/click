# A resource can hide the pointer that stores its quantity

The pointer is a private witness. Checking the declared fact about that
pointer needs the held body before the proof has a name for the count.
Opening the body then gives the bound on the read through that witness.

```c filename=holder.c
struct holder { int *counter; };
void hold(struct holder *h, int *p) {}
```

```click
verifying "holder.c";
abstract resource credit(p: int32*);
resource hidden(h: struct holder*, p: int32*) {
    owns *h;
    let ptr: int32* where h->counter == ptr;
    owns *ptr;
    owns *ptr of credit(p);
}
void hold(struct holder* h, int32* p) {
    owns hidden(h, p);
} by {
    observe(hidden(h, p));
    let { ptr: n } = unfold(hidden(h, p));
    have *n >= 0;
    step_until(function.exit);
    fold(hidden(h, p));
    close();
}
```

```expect
pass
```
