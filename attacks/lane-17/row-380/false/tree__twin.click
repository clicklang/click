verifying "tree__twin.c";
spec enum T { E, N(T, T) }
resource tree_at(p: struct tn*) { field model: T; match model { T::E => { fact p == 0; }, T::N(a, b) => { owns allocation(p, sizeof(struct tn)); owns *p; owns l: tree_at(p->l); owns r: tree_at(p->r); fact p != 0; fact l.model == a; fact r.model == b; }, } }
extern void drop(struct tn* p) { consumes x: tree_at(p); }
int32 f(struct tn* p, struct tn* q) { consumes x: tree_at(p); requires p != 0; requires q == p; ensures 0 == 0; } by { step(drop, { x: x }); step_until(function.exit); close(); }
