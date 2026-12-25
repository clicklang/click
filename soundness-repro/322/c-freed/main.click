verifying "t.c";
resource owner(p: int32*) { owns allocation(p, 4u64); owns *p; }
abstract resource held(p: int32*);
extern void put(int32* p) { moves_in owner(p); produces held(p); }
extern void take(int32* p) { consumes held(p); moves_out owner(p); }
void destroy(int32* p) { consumes held(p); ensures true; } by { step(); unfold(owner(p)); step_until(function.exit); }
int32 go() { ensures result == 0; } by { step(); step(); if (p == 0) { step_until(function.exit); close(); } else { step_until(statement(3).entry); fold(owner(p)); step(); step(); step(); step(); if (q == 0) { step_until(function.exit); close(); } else { step_until(function.exit); close(); } } }
