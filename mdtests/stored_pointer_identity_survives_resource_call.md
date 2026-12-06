# A stored pointer keeps its block identity across a framed call

```c filename=store_before_resource_call.c
struct Node { unsigned long tag; struct Node *next; };
struct Root { struct Node *node; };
void helper(struct Node *p, struct Node *q, struct Root *root) { root->node = q; }
struct Node *choose(struct Node *q) { return q; }
void caller(struct Node *p, struct Node *q, struct Node *t, struct Root *root) {
    struct Node *r = choose(q);
    struct Node *s = choose(t);
    r->next = s->next;
    p->next = q;
    helper(p, q, root);
}
```
```click
import click::separation;
verifying "store_before_resource_call.c";
spec enum Tag { Here, }
resource link(p: struct Node*, root: struct Root*) {
    field model: Tag;
    owns root->node;
    fact model == Tag::Here;
    fact root->node == p;
}
void helper(struct Node* p, struct Node* q, struct Root* root) {
    consumes before: link(p, root);
    owns p->tag;
    produces after: link(q, root);
    ensures p->tag == old(p->tag);
} by {
    unfold(before); step_until(function.exit);
    let after = fold(link(q, root), { model: Tag::Here }); close();
}
struct Node* choose(struct Node* q) {
    consumes q->next;
    requires q->next == 0;
    produces result->next;
    ensures result->next == 0;
}
void caller(struct Node* p, struct Node* q, struct Node* t, struct Root* root) {
    consumes before: link(p, root);
    owns p->tag;
    owns p->next;
    consumes q->next;
    consumes t->next;
    requires q->next == 0;
    requires t->next == 0;
    produces after: link(q, root);
} by {
    step_until(call(helper, 0).entry);
    have at(statement(3).entry, r->next) == 0 by close();
    have separate(memory(p->next), memory(r->next)) by close();
    have separate(statement(3).footprint, memory(r->next)) by {
        deduce(separate(memory(p->next), memory(r->next)));
    }
    have at(statement(3).exit, r->next) == at(statement(3).entry, r->next) by {
        preserve(memory(r->next), statement(3));
    }
    have r->next == 0 by {
        rewrite(r->next, at(statement(3).entry, r->next));
        close();
    }
    let {after: after} = step(helper, {before: before});
    have separate(at(statement(4).entry, before) * memory(p->tag), memory(r->next)) by close();
    have contains(at(statement(4).entry, before) * memory(p->tag), call(helper, 0).footprint) by close();
    apply(separation::contains_refl(memory(r->next)));
    apply(separation::separate_restrict(at(statement(4).entry, before) * memory(p->tag), memory(r->next),
        call(helper, 0).footprint, memory(r->next)));
    have r->next == at(statement(4).entry, r->next) by {
        preserve(memory(r->next), call(helper, 0));
    }
    have r->next == 0;
}
```

```expect
pass
```
