resource cell(p: int32*) { field v: int32; owns p[0..1]; fact p[0] == v; fact (let w: int32 = 1; w) == 1; }
verifying "t.c";
void f(int *p) {
    consumes p[0..1];
    produces c: cell(p);
} by { step(); let c = fold(cell(p), { v: 7 }); step_until(function.exit); close(); }
