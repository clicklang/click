# A resource may own memory through pointers it also owns

Every pointer a clause loads is a cell the same body owns, so nothing else can
change it while the resource is folded. The clauses may come in any order.

```c filename=pointer_chain.c
int cell(int **pp) { **pp = 7; return **pp; }
int deep(int ***ppp) { ***ppp = 8; return ***ppp; }
```

```click
resource tgt(pp: int32**) {
    owns **pp;
    owns *pp;
}

resource deep_tgt(ppp: int32***) {
    owns ***ppp;
    owns *ppp;
    owns **ppp;
}


verifying "pointer_chain.c";


int32 cell(int32** pp) {
    owns tgt(pp);
    ensures result == 7;
} by {
    unfold(tgt(pp));
    step();
    step();
    fold(tgt(pp));
    close();
}

int32 deep(int32*** ppp) {
    owns deep_tgt(ppp);
    ensures result == 8;
} by {
    unfold(deep_tgt(ppp));
    step();
    step();
    fold(deep_tgt(ppp));
    close();
}
```

```expect
pass
```
