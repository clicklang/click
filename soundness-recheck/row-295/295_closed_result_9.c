void hide(int *y) { }
void give(int **p, int *y) { *p = y; *y = 9; }
void back(int *y) { }
int f(void) { int x = 1, y = 2; int *p = &x; hide(&y); give(&p, &y); back(&y); return y; }
