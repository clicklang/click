# A global a call writes while returning moved memory in a record keeps no earlier value

`pass` owns `s` for the call, so it may write it. The record it returns is created
after that write, and the value 10 from before the call is gone.

```c filename=a_global_a_call_writes_while_returning_moved_memory_in_a_record_keeps_no_earlier_value.c
int s;
struct slot { int *p; };
void hide(int *d);
struct slot pass(struct slot x, int *g);
int f(int *b) {
    struct slot w;
    hide(b);
    s = 10;
    w.p = b;
    w = pass(w, &s);
    return s;
}
```

```click
verifying "a_global_a_call_writes_while_returning_moved_memory_in_a_record_keeps_no_earlier_value.c" as file;

abstract resource stash(d: int32*);
resource box(q: int32*) { owns *q; }

extern void hide(int32* d) { consumes *d; produces stash(d); }
extern struct slot pass(struct slot x, int32* g) {
    consumes stash(x.p);
    owns *g;
    produces box(result.p);
    ensures result == x;
}

int32 f(int32* b) {
    consumes *b;
    owns file::s;
    ensures result == 10;
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail: result == 10
```
