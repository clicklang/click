# Equality lost by #8046 (not a soundness hole)

THE LOST FACT IS REDUCED. a6a996597e proves this; d692edda13 says "could not establish", without running out of budget:

```c
struct node { unsigned long word; struct node *right; };
void ext(struct node *q) { q->word = 1; }
void f(struct node *id, struct node *parent, struct node *q, struct node *above) {
    ext(q);
    parent->word += 1;
}
```
```click
verifying "r.c";
resource tag(p: struct node*, up: struct node*) {
    field w: uint64;
    owns p->word;
    fact p->word == w;
    fact aligned(up, 8);
    fact p->word == address(up) + (p->word & 1);
    fact ((p->word & ~3) as (struct node *)) == up;
}
void ext(struct node* q) { owns q->word; } by { step(); step(); close(); }
void f(struct node* id, struct node* parent, struct node* q, struct node* above) {
    consumes t: tag(id, above);
    owns q->word;
    requires parent == id;
    requires (t.w & 1) == 0;
    ensures ((id->word & ~3) as (struct node *)) == above;
} by {
    step();
    unfold(t);
    have (id->word & 1) == 0 by close();
    have ((address(above) + 1) & ~3) == address(above) by { deduce(aligned(above, 8)); }
}
```
IT NEEDS BOTH THE CALL AND THE SECOND NAME. Without the call, or with the store through `id`, both builds prove it.

SO YOUR SENTENCE IS NOT QUITE RIGHT, and neither was mine. The read through the owned name is still followed across the call. What the two builds print as known facts:
- a6a996597e: `at(statement(0).effect, parent->word) == at(statement(0).effect, id->word)`, and the cast fact about `at(statement(0).effect, id->word)`. Both names are read at one state.
- d692edda13: `at(statement(0).effect, parent->word) == old(id->word)`, and the cast fact about `old(id->word)`. The owned name now moves back to before the call; the other name doesn't, because that takes `parent == id`. The two names of one cell end up at different states.
THE MISSING EQUALITY: `((parent->word & ~3) as (struct node *)) == above` after the call. Stating it restores the proof. Stating `parent->word == id->word`, or the same with `& ~3`, does not: the values are known equal, but the cast fact isn't carried over.
WHERE: `ProgramPoint::unchanged_since` in program_point.rs, the new loop that moves a read back through a call. That the old build carried the cast by comparing addresses within one state is my inference, not something I traced.

