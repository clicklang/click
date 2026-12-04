# A store through an alias reads back the same word whatever its low bits

`parent->pc += 1` stores `w + 1` whether or not a fact says the low bit of `w`
is clear. Lowering is fact-stable, so the read through `id` and the read
through `parent` see the same stored term with and without that fact.

```c filename=r4.c
struct node { unsigned long pc; };
void f(struct node *parent, struct node *id) {
    parent->pc += 1;
}
```

```click
import click::integer;
verifying "r4.c";
void f(struct node *parent, struct node *id) {
    requires parent == id;
    owns id->pc;
    requires (id->pc & 1) == 0;
    ensures id->pc == integer::uint64_wrapping_add(old(id->pc), 1u64);
} by {
    mark before;
    have parent->pc == id->pc by { rewrite(parent, id); close(); }
    step();
    have id->pc == integer::uint64_wrapping_add(at(before, id->pc), 1u64) by {
        unfold(integer::uint64_wrapping_add(at(before, id->pc), 1u64)); close();
    }
    have parent->pc == integer::uint64_wrapping_add(at(before, parent->pc), 1u64) by {
        rewrite(parent->pc, id->pc);
        rewrite(at(before, parent->pc), at(before, id->pc)); close();
    }
    step_until(function.exit);
}
```

```expect
pass
```
