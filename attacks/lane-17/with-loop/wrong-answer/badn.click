verifying "badn.c";

resource cell(p: int32*) { owns *p; }

extern void put(int32* p) { consumes *p; }

extern int32* get() {
    produces *result;
    ensures *result == 7;
}

int32 f(int32* p, int32 n) {
    owns cell(p);
    ensures result == 5;
} by {
    step(); step(); step(); step(); step(); step();
    with (cell(p)) {
        branch {
            true => { loop { decreases 1 - i; invariant i <= 1; } }
            false => {}
        }
        step();
        step(get);
        step();
        step();
    }
    step_until(function.exit);
    close();
}
