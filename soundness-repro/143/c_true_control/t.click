authorized resource item(p: int32*) {}
verifying "t.c";
void forge(int32 *p, int32 *q) { requires count(item(p)) == 0; owns authority(item(p)); owns *q; produces item(p); ensures *q == 5; } by { create(item(p)); step(); step_until(function.exit); close(); }
int32 run() { ensures result == 5; } by { step(); step(); step(); step(); create(authority(item(&a))); step(); destroy(item(&a)); destroy(authority(item(&a))); step_until(function.exit); close(); }
