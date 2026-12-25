void take(int *p) { }
void give(int *p) { *p = 9; }
int f(void) { int y = 7; take(&y); give(&y); return y; }
