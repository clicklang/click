# A loop passes an owner to a call that returns it

Each pass gives `h` to `poke` and gets it back. The call ends the record that
the fields are written, and the owner it returns holds them written again.

```c filename=a.c
struct node { int v; };
struct owner { struct node *p; int k; };
void poke(struct owner *o);
int f(struct owner *a, int k) {
    int i = 0;
    while (i < k) {
        poke(a);
        i = i + 1;
    }
    return 0;
}
```

```click
verifying "a.c";
resource held(o: struct owner*) { field q: struct node*; owns *o; fact o->p == q; }
extern void poke(struct owner* o) { consumes h: held(o); produces g: held(o); }
int32 f(struct owner* a, int32 k) {
    owns h: held(a);
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases k - i;
        owns h: held(a);
        maintain by {
            step_until(call(poke, 0).entry);
            let { g: h } = step(poke, { h: h });
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
