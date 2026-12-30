# A recorded exit state is named after an unfold

The fold and unfold change no byte, so the proof is still at the exit of the
store. The unfold names the cell `p->data` in the memory of that point. A
`have` about `at(statement(0).exit, ...)` is about the memory recorded there.

```c filename=cell.c
struct a { int *data; int n; };
void h(int *z);

int set_cell(struct a *p, int i, int *z) {
    p->data[i] = 3;
    h(z);
    return 0;
}
```

```click
verifying "cell.c";

resource pair(p: struct a*) {
    field d: int32*;
    owns *p;
    owns p->data[0..8];
    fact p->data == d;
}

extern void h(int32* z) {
    owns *z;
    ensures true;
}

int32 set_cell(struct a* p, int32 i, int32* z) {
    requires 0 <= i;
    requires i < 8;
    owns *p;
    owns p->data[0..8];
    owns *z;
    requires separate(memory(*p), memory(p->data[0..8]));
    ensures result == 0;
} by {
    step();
    let k = fold(pair(p), { d: p->data });
    let { d: q } = unfold(k);
    have at(statement(0).exit, defined(p->data[i])) by { close(); }
    step();
    step();
    close();
}
```

```expect
pass
```
