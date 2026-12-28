verifying "innerfree_dropc_argnext_0.cpp";
Node* make(int32 v) {
    ensures result != 0;
    ensures aligned(result, 8);
    produces allocation(result, sizeof(Node));
    produces *result;
}
resource cell(p: Node*) {
    owns allocation(p, sizeof(Node));
    owns *p;
    fact p != 0;
    fact aligned(p, 8);
}
void dropc(Node* n) {
    consumes cell(n);
} by {
    unfold(cell(n));
    step_until(function.exit);
    close();
}
int32 isnull(Node* p) {
    ensures true;
}
int32 f(bool t) {
    ensures true;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
        maintain by {
            step_until(loop(1).entry);
            loop {
                invariant 0 <= i and i < 3;
                invariant 0 <= j and j <= 2;
                decreases 2 - j;
                maintain by {
                    step_until(call(dropc, 0).entry);
            fold(cell(d));
                }
            }
        }
    }
    step_until(function.exit);
    close();
}
