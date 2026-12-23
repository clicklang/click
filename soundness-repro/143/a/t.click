authorized resource item(p: int32*) {}
resource z(p: int32*, q: int32*) { if count(item(p)) == 1 { owns *q; } }
verifying "t.c";
void forge(int32 *p, int32 *q) { requires count(item(p)) == 0; owns authority(item(p)); produces item(p); } by { fold(z(p, q)); create(item(p)); unfold(z(p, q)); step(); step_until(function.exit); close(); }
int32 run() { ensures result == 1; } by { step(); step(); step(); step(); create(authority(item(&a))); step(); destroy(item(&a)); destroy(authority(item(&a))); step_until(function.exit); close(); }
