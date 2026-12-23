verifying "t.c";
resource Cell(p: int32*) { owns p[0..1]; }
int32 get(int32* p) { owns Cell(p); ensures result == result; } by { unfold(Cell(p)); step_until(function.exit); fold(Cell(p)); }
int32 top() { ensures result == result; } by { step(); step(); fold(Cell(&a)); step(); unfold(Cell(&a)); }
