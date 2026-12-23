verifying "t.c";
resource cell(p: int32*) { owns *p; fact *p == 0; }
void set(int32* p) { owns *p; ensures *p == 7; }
int32 f(int32* p) { owns cell(p); ensures false; } by {
    with(cell(p)) { step(); }
    step_until(function.exit); close();
}
