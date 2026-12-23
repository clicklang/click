void take(int *p);
void give(int *p);
int f(void) { int y = 0; take(&y); give(&y); return y; }
