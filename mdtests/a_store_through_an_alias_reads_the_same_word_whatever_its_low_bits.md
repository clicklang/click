# A store through an alias reads back the same word whatever its low bits

`parent->pc += 1` stores `w + 1` whether or not a fact says the low bit of `w`
is clear. Lowering is fact-stable, so the stored term is the same with the
fact, with its `0u64` spelling, and without it. A logical read names its
version under any spelling of the address: the equality graph relates
`parent->pc` and `id->pc` to the stored word, never an exact-spelling lookup.

```c filename=alias_add.c
struct node { unsigned long pc; };
void with_fact(struct node *parent, struct node *id) {
    parent->pc += 1;
}
void with_wide_fact(struct node *parent, struct node *id) {
    parent->pc += 1;
}
void without_fact(struct node *parent, struct node *id) {
    parent->pc += 1;
}
```

```click
import click::integer;
verifying "alias_add.c";
void with_fact(struct node *parent, struct node *id) {
    requires parent == id;
    owns id->pc;
    requires (id->pc & 1) == 0;
    ensures id->pc == integer::uint64_wrapping_add(old(id->pc), 1u64);
} by {
    have parent->pc == id->pc by { rewrite(parent, id); close(); }
    step();
    have id->pc == integer::uint64_wrapping_add(at(statement(0).entry, id->pc), 1u64) by {
        reveal(integer::uint64_wrapping_add(at(statement(0).entry, id->pc), 1u64)); close();
    }
    have parent->pc == integer::uint64_wrapping_add(at(statement(0).entry, parent->pc), 1u64) by {
        rewrite(parent->pc, id->pc);
        rewrite(at(statement(0).entry, parent->pc), at(statement(0).entry, id->pc)); close();
    }
    step_until(function.exit);
}
void with_wide_fact(struct node *parent, struct node *id) {
    requires parent == id;
    owns id->pc;
    requires (id->pc & 1) == 0u64;
    ensures id->pc == integer::uint64_wrapping_add(old(id->pc), 1u64);
} by {
    have parent->pc == id->pc by { rewrite(parent, id); close(); }
    step();
    have id->pc == integer::uint64_wrapping_add(at(statement(0).entry, id->pc), 1u64) by {
        reveal(integer::uint64_wrapping_add(at(statement(0).entry, id->pc), 1u64)); close();
    }
    have parent->pc == integer::uint64_wrapping_add(at(statement(0).entry, parent->pc), 1u64) by {
        rewrite(parent->pc, id->pc);
        rewrite(at(statement(0).entry, parent->pc), at(statement(0).entry, id->pc)); close();
    }
    step_until(function.exit);
}
void without_fact(struct node *parent, struct node *id) {
    requires parent == id;
    owns id->pc;
    ensures id->pc == integer::uint64_wrapping_add(old(id->pc), 1u64);
} by {
    have parent->pc == id->pc by { rewrite(parent, id); close(); }
    step();
    have id->pc == integer::uint64_wrapping_add(at(statement(0).entry, id->pc), 1u64) by {
        reveal(integer::uint64_wrapping_add(at(statement(0).entry, id->pc), 1u64)); close();
    }
    have parent->pc == integer::uint64_wrapping_add(at(statement(0).entry, parent->pc), 1u64) by {
        rewrite(parent->pc, id->pc);
        rewrite(at(statement(0).entry, parent->pc), at(statement(0).entry, id->pc)); close();
    }
    step_until(function.exit);
}
```

```expect
pass
```
