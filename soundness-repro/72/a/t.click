verifying "t.c";
import click::separation;
resource bag(h: struct h*) { owns h->p; owns *(h->p); }
void bump(struct h* h) { owns bag(h); ensures h->p == old(h->p); } by { unfold(bag(h)); step_until(function.exit); fold(bag(h)); }
int32 caller(struct h* h, int32* q) { owns bag(h); consumes *q; ensures result == 1; } by {
    have separate(bag(h), memory(*q)) by { close(); }
    unfold(bag(h)); step(); step(); fold(bag(h));
    step();
    have contains(bag(h), statement(2).footprint) by { close(); }
    apply(separation::contains_refl(memory(*q)));
    apply(separation::separate_restrict(bag(h), memory(*q), statement(2).footprint, memory(*q)));
    have at(statement(2).exit, *q) == at(statement(2).entry, *q) by { close(); }
    unfold(bag(h)); step_until(function.exit); fold(bag(h)); close();
}
