spec enum Model { Empty, Value(int32) }
resource cell(p: int32*) {
    field model: Model;
    match model {
        Model::Empty => { fact p == 0; },
        Model::Value(v) => { owns p[0..1]; fact p[0] == v; },
    }
}
verifying "t.c";
extern void drop_cell(int32* p) { consumes c: cell(p); }
int32 f(int32* p) {
    requires p != 0;
    consumes c: cell(p);
    requires c.model != Model::Empty;
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        owns c: cell(p);
        decreases 2 - i;
        invariant i >= 0 and i <= 2;
        invariant i == at(loop(0).entry, i) implies c.model != Model::Empty;
        maintain by {
            step(); step(); step();
            let c = fold(cell(p), { model: Model::Empty });
            step();
        }
    }
}
