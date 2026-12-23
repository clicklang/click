verifying "t.c";
resource cell(p: int32*) { owns *p; fact *p == 0; }
int32 check(int32* p) { owns cell(p); ensures result == 0; } by {
   observe(cell(p)); step_until(function.exit); close(); }
int32 use() { ensures result == 0; } by {
    step(); step(); fold(cell(&s.x)); step(); step_until(function.exit); close(); }
