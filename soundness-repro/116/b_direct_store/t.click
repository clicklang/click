resource cells(data: int32*, occ: int32*) {
    owns occ[0..1];
    forall (k: int32) where 0 <= k and k < 1 {
        if occ[k] == 0 { owns data[k..k + 1]; }
    }
}
verifying "t.c";
int32* where() { ensures result == &G[0]; }
void f(int32* data) {
    owns G[0..1];
} by {
    step(); step(); step(); step();
    have q == &G[0];
    have q[0] == 1 by { rewrite(q, &G[0]); close(); }
    have forall (k: int32) { 0 <= k and k < 1 implies q[k] == 1 } by {
        intro() { intro() { have k == 0; rewrite(k, 0); close(); } }
    }
    fold(cells(data, q)[..]);
    step();
    have q[0] == 0 by { rewrite(q, &G[0]); close(); }
    unfold(cells(data, q)[0]);
    step();
    step_until(function.exit);
    close();
}
int32 g(int32* data) {
    owns G[0..1];
    owns data[0..1];
    ensures result == 1;
}
