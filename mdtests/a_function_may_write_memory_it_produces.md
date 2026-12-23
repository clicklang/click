# A function may write memory it produces

`f` gets the cell from `mk` and hands it to its caller, whose value for it
its contract makes unknown. Receiving it, or storing through the pointer in
it, writes nothing the contract leaves out.

```c filename=make_cell.c
void mk(int **o, int *p);

int f(int **o) {
    int x = 1;
    mk(o, &x);
    **o = 2;
    return x;
}
```

```click
verifying "make_cell.c";

extern void mk(int32** o, int32* p) {
    produces o[0..1];
    ensures *o == p;
}

int32 f(int32** o) {
    produces o[0..1];
    ensures result == 2;
}
```

```expect
pass
```
