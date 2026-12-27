# A field stays viewable after an unfold at function entry

Unfolding a resource at function entry names its cells but changes no memory.
A step that writes only a local then leaves the unfolded fields viewable, and
`close()` proves it from the ownership the unfold gave.

```c filename=viewability_after_an_entry_unfold.c
struct box { int32 a; int32 b; };

int32 viewability_after_an_entry_unfold(struct box *p) {
    int32 x;
    x = 3;
    return x;
}
```

```click
verifying "viewability_after_an_entry_unfold.c";

resource pair(p: struct box *) {
    owns p->a;
    owns p->b;
}

int32 viewability_after_an_entry_unfold(struct box *p) {
    owns pair(p);
    ensures result == 3;
} by {
    unfold(pair(p));
    step();
    have viewable(p->a) by { close(); }
    fold(pair(p));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
