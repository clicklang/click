verifying "t.c";
resource cell(p: int32*) { owns *p; }
void g(int32* q) { owns cell(q); } by { unfold(cell(q)); step(); fold(cell(q)); step_until(function.exit); close(); }
int32 f(int32* p, int32* q) { owns cell(p); requires p == q; ensures result == 5; } by {
    with(cell(p)) { step(); step(); step(); }
    close();
}
