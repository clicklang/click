void h1(int *o) { *o = *o + 0; }
void h2(int *o) { *o = *o + 0; }
void h3(int *o) { *o = *o + 0; }
void h4(int *o) { *o = *o + 0; }
void h5(int *o) { *o = *o - 1; }
void h6(int *o) { *o = *o + 1; }
void h7(int *o) { *o = *o + 2; }
void h8(int *o) { *o = *o + 0; }
void h10(int *o) { *o = *o + 1; }
void h11(int *o) { *o = *o - 1; }
int f(int *o, int b) { if (b) { h10(o); } else { h10(o); } h5(o); h10(o); h2(o); return *o; }
