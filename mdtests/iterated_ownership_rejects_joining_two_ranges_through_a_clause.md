# A clause does not join two ranges into one that is too long

`h` owns two ranges of 300,000,000 `int64` cells. It folds each one into the
clause as one element, then unfolds the clause whole as `d[0..600000000]`. One
range holds at most 536,870,911 such cells, and `g` relies on that. Without the
check, `h` was proved to return 1, and it returns 0.

```c filename=blocks.c
int g(int64* d, int n) { return n <= 536870911; }
int h(int64* d, int* occ, int m, int e) {
    occ[0] = 1;
    occ[1] = 1;
    occ[0] = 0;
    occ[1] = 0;
    return g(d, 600000000);
}
```

```click
resource blocks(d: int64*, occ: int32*) {
    owns occ[0..2];
    forall (k: int32) where 0 <= k and k < 2 {
        if occ[k] == 0 {
            owns d[300000000 * k..300000000 * k + 300000000];
        }
    }
}

verifying "blocks.c";

int32 g(int64* d, int32 n) {
    owns d[0..n];
    ensures result == 1;
}

int32 h(int64* d, int32* occ, int32 m, int32 e) {
    requires m == 300000000;
    requires e == 600000000;
    consumes d[0..m];
    consumes d[m..e];
    consumes occ[0..2];
    ensures result == 1;
} by {
    step();
    step();
    have forall (k: int32) { 0 <= k and k < 2 implies occ[k] == 1 } by {
        intro() {
            intro() {
                cases {
                    k == 0 => { close(); }
                    k != 0 => { have k == 1 by close(); close(); }
                }
            }
        }
    }
    fold(blocks(d, occ)[..]);
    step();
    fold(blocks(d, occ)[0]);
    step();
    fold(blocks(d, occ)[1]);
    have forall (k: int32) { 0 <= k and k < 2 implies occ[k] == 0 } by {
        intro() {
            intro() {
                cases {
                    k == 0 => { close(); }
                    k != 0 => { have k == 1 by close(); close(); }
                }
            }
        }
    }
    unfold(blocks(d, occ)[..]);
    step();
    step();
    close();
}
```

```expect
fail: the unfolded cells may not fit in one `int32` range
```
