# A composite observation in have keeps its views local

The scope returns its proved proposition. The enclosing proof still
has no permission to observe the innermost resource.

```c filename=observe_in_have_keeps_its_views_local.c
void keep(int *p) {}
```

```click
verifying "observe_in_have_keeps_its_views_local.c";

resource cell(p: int32*) {
    owns p[0..1];
}

resource inner(p: int32*) { owns cell(p); }
resource outer(p: int32*) { owns inner(p); }

void keep(int32* p) {
    owns outer(p);
    ensures true;
} by {
    have p == p by {
        observe(outer(p));
        observe(inner(p));
        observe(cell(p));
        observe(p[0..1]);
        close();
    }
    observe(cell(p));
}
```

```expect
fail: missing resource fact `views cell(p)`
```
