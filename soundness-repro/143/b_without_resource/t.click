authorized resource item(p: int32*) {}
verifying "t.c";
void forge(int32 *p, int32 *q) { requires count(item(p)) == 0; owns authority(item(p)); produces item(p); } by { create(item(p)); step(); step_until(function.exit); close(); }
