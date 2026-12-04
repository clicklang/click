# A store-search miss the path learns later asks for an earlier split

`g[u] = 7` drops the cached `g[0]` unless `u != 0` is known before the store.
The second `ensures` splits on `u` only after the store has run, so in the
case `u != 0` the refusal's facts already hold the disequality the store
search could not prove. Stating it again is no repair; the line says the fact
holds here but was not known before the statement, and asks for the split
before it or a `preserve` across it.

```c filename=store_search_miss_learned_late.c
int32 g[4];

int32 read_back(int32 u) {
    int32 r;
    g[0] = 3;
    g[u] = 7;
    r = g[0];
    return r;
}
```

```click
verifying "store_search_miss_learned_late.c";

int32 read_back(int32 u) {
    requires 0 <= u;
    requires u < 4;
    owns g[0..4];
    ensures u == 0 or result == 3;
}
```

```expect
fail: statement(2).region(1) may have overwritten `g[0]`; `u != 0` holds here but was not known before statement(2).region(1); split on it before statement(2).region(1), or prove the cell unchanged across statement(2).region(1) with `preserve`
```
