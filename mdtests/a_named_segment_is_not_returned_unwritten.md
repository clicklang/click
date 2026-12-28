# A named memory segment is not returned unwritten

`hide` may leave `*p` unwritten, so `clear` cannot give it back as written memory. The
name on the clause does not change what it promises. If it did, `read` would read a
byte nobody wrote.

```c filename=named.c
void hide(int *p);
void clear(int *p) { hide(p); }
int read(int *p) { clear(p); return *p; }
```

```click
verifying "named.c";

extern void hide(int32* p) {
    consumes *p;
    produces uninitialized(*p);
}

void clear(int32* p) {
    consumes before: *p;
    produces after: *p;
} by {
    step();
    step();
    close();
}

int32 read(int32* p) {
    owns cell: *p;
    ensures result == result;
} by {
    let { after: cleared } = step(clear, { before: cell });
    step();
    close();
}
```

```expect
fail: the function produces `p[0]` as initialized memory, but has not initialized every byte of it
```
