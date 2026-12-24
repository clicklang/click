verifying "t.c";
import click::separation;
resource vec(n: int32*, d: int32*) { field tag: int32; owns *n; owns d[0..*n]; }
void put(int32* n, int32* d) {
    owns v: vec(n, d);
    requires *n == 2;
    ensures *n == 2;
} by { unfold(v); step(); fold(v); step(); close(); }
void f(int32* n, int32* d, int32* slot) {
    consumes v: vec(n, d);
    consumes d[1..2];
    requires *n == 1;
    requires slot == &d[1];
    requires *slot == 4;
    requires separate(v, memory(*slot));
    requires separate(memory(*n), memory(*slot));
    produces *n;
    produces d[0..2];
    ensures *slot == 4;
} by {
    unfold(v); step(); fold(v);
    have separate(v, memory(*slot)) by close();
    have *slot == 4 by close();
    step();
    have contains(at(statement(1).entry, v), statement(1).footprint) by close();
    apply(separation::contains_refl(memory(*slot)));
    apply(separation::separate_restrict(at(statement(1).entry, v), memory(*slot), statement(1).footprint, memory(*slot)));
    have *slot == at(statement(1).entry, *slot) by close();
    have *slot == 4 by close();
    unfold(v);
    step(); close();
}
int32 go(int32* n, int32* a, int32* s) {
    owns *n; owns a[0..1]; owns *s;
    requires s == &a[1];
    ensures result == 4;
} by {
    have separate(memory(*n), memory(*s)) by close();
    step(); step();
    let v = fold(vec(n, a), { tag: 0 });
    have separate(v, memory(*s)) by close();
    step(f, { v: v });
    step(); close();
}
int32 run() { ensures result == 4; } by { step_until(function.exit); close(); }
