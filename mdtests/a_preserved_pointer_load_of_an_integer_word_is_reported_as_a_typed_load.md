# A preserved pointer load of an integer word is reported as a typed load

`load<uint64 *>(new)` reads the `unsigned long` word `new->pc` as a complete
pointer: it carries the pointer provenance a later cast of the word keeps,
which `new->pc`, the integer read of that word, does not. Each is preserved
across the store to `old->pc` below. A report must list both facts and spell
the pointer read as a typed load, `load<Pointer>(new)`, the form the raiser
gives it, which lowers back to the same fact. Spelled with the field's name,
`new->pc`, it read as the integer preservation a second time.

```c filename=g.c
struct node { unsigned long pc; };
void g(struct node *old, struct node *new) { new->pc = old->pc; old->pc = 0; }
```

```click
verifying "g.c";
void g(struct node* old, struct node* new) {
    owns old->pc;
    owns new->pc;
    ensures true;
} by {
    step();
    let s1 = region(1).entry;
    step();
    have separate(memory(old->pc), memory(new->pc)) by { close(); }
    have separate(statement(1).footprint, memory(new->pc)) by {
        deduce(separate(memory(old->pc), memory(new->pc)));
    }
    have new->pc == at(s1, new->pc) by {
        preserve(memory(new->pc), statement(1));
    }
    have load<uint64 *>(new) == at(s1, load<uint64 *>(new)) by {
        preserve(memory(new->pc), statement(1));
    }
    have new->pc == 5 by close();
    step_until(function.exit);
}
```

```expect
fail: load<Pointer>(new) == at(statement(0).exit, load<Pointer>(new))
```
