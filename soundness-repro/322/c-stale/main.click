verifying "t.c";
resource cell(p: int32*) { owns *p; }
abstract resource held(p: int32*);
extern void put(int32* p) { moves_in cell(p); produces held(p); }
extern void take(int32* p) { consumes held(p); moves_out cell(p); }
void bump(int32* p) { owns held(p);  } by { step(); unfold(cell(p)); step(); fold(cell(p)); step(); step_until(function.exit); close(); }
int32 go(int32* p) { owns *p; ensures result == 5; } by {
  step(); fold(cell(p)); step(); step(); step(); unfold(cell(p)); have *p == 5 by { close(); } step_until(function.exit); close(); }
