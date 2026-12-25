void take(int *p) { }
void give(int *p) { *p = 9; }
int f(int *y) { *y = 7; give(y); return *y; }
