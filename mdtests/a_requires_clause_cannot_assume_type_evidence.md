# A `requires` clause cannot assume type evidence

`is_a<T>(p)` holds only where the proof has evidence for it: an opened typed
resource, a typed call's domain, or an allocation. A contract cannot assume
it, so the clause is refused rather than silently left out of the contract,
where neither the body nor its callers would see it.

```c filename=requires_is_a.c
struct node { unsigned long word; };
void keep(struct node *p) {}
```

```click
verifying "requires_is_a.c";

void keep(struct node* p) {
    requires is_a<struct node>(p);
    ensures true;
} by {
    have is_a<struct node>(p) by close();
    step_until(function.exit);
}
```

```expect
fail: `requires` clause 1 of `keep` states `is_a<struct node>(p)`, which a contract cannot assume: type evidence comes from a typed resource, a typed call's domain, or an allocation
```
