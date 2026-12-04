# A cast pointer refusal names the provenance its sides differ in

A pointer converted from an integer keeps the provenance of the word it was
read from. Preserving `old->pc` as an integer across the store carries its
value, so both sides of this `ensures` are the same address and print alike,
but not the pointer provenance the cast inherits. The refusal says which read
each side's provenance comes from and that the word must also be preserved as
a complete pointer read (`load<uint64 *>(old)`), which closes the goal.

```c filename=f.c
struct node { unsigned long pc; struct node *child; };
void f(struct node *old, struct node *parent) { parent->child = old; }
```

```click
verifying "f.c";
void f(struct node* old, struct node* parent) {
    owns old->pc;
    owns parent->child;
    ensures ((old->pc & ~3) as (struct node *)) == old((old->pc & ~3) as (struct node *));
} by {
    step();
    have separate(memory(parent->child), memory(old->pc)) by { close(); }
    have separate(statement(0).footprint, memory(old->pc)) by {
        deduce(separate(memory(parent->child), memory(old->pc)));
    }
    have old->pc == at(statement(0).entry, old->pc) by {
        preserve(memory(old->pc), statement(0));
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: the left side's pointer takes its provenance from `old->pc` in the memory recorded at `region(1).exit`, the right side's from `old->pc` in the function-entry memory
```
