# A generic pointer theorem can take a separate resource descriptor

The address of the first link has type `struct node**`. The two neighboring
fields occupy two pointer slots. The independent descriptor for `count`
does not supply an element type.

```c filename=links.c
struct node { struct node *left; struct node *right; int count; };
void inspect(struct node *p) {}
```

```click
verifying "links.c";
import click::separation;

theorem first<T>(links: T*, frame: Resource) {
    ensures contains(memory(links[0..2]) * frame, memory(links[0])) by {
        apply(separation::contains_left(memory(links[0..2]), frame));
        apply(separation::contains_element(links, (0 : int32), 2, 0));
        apply(separation::contains_trans(memory(links[0..2]) * frame,
            memory(links[0..2]), memory(links[0])));
        close();
    }
}

void inspect(struct node *p) {
    ensures true;
} by {
    have contains(memory({p->left, p->right}) * memory(p->count), memory(p->left)) by {
        apply(first(&p->left, memory(p->count)));
        close();
    }
    step_until(function.exit);
    close();
    close(); close(); close();
}
```

```expect
pass
```
