# Using a list's first node after a call freed the list

```c
void drop(struct node *p);   // consumes the list at p

int f(struct node *p, struct node *q) {   // q == p
    drop(p);
    return p == q;           // p may point to a freed block
}
```

**Today** Click accepts this, and a compiler can give a wrong result.

**With the fix** Click refuses using `p`, or a pointer equal to it, after the call. If something the
call gives back could own the node, `p` stays usable.

**Lost:** one of 28 correct list programs tried. The call takes the list and gives back an abstract
resource that doesn't say it holds the block. Click already refuses that when the call takes a plain
allocation.

**Regained:** after a call returns `p` itself and the result is freed, other pointers can be used again.
Today Click refuses them.

**Cost:** 283 source lines, and a little more work for each list given to a call.

**Still accepted:** the same mistake after a loop that frees the list, and with a pointer to the second
or a later node. The loop is the next change.
