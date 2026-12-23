void grow(int **pp, int *r) { *pp = r; r[0] = 7; }
int witness(int **pp, int *r) { r[0] = 5; grow(pp, r); return r[0]; }
