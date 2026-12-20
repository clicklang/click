# A pointer converted from a word is reported as its cast

A pointer converted from an integer word is the conversion written in the
source, `(word as (T *))`. A report spells it that way, as the raiser does, at
the type and pointee struct the pointer retains, here `struct node *`, never with the
verifier's internal name for the conversion, `$integer-address(word)`, which
is not Click and does not parse.

Both sides of the `ensures` are the same conversion of `old->pc`'s entry
value, so the report shows both values with one spelling. They still differ in
provenance, since the word was preserved only as an integer (see
`a_cast_pointer_refusal_names_the_provenance_its_sides_differ_in.md`).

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
fail: left side evaluated to ((old(old->pc) & 18446744073709551612u64) as (struct node *)), right side evaluated to ((old(old->pc) & 18446744073709551612u64) as (struct node *))
```
