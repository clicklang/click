void h0(int *o) { *o = *o + 2; }
void h3(int *o) { *o = *o + 0; }
void h5(int *o) { *o = *o + 2; }
void h6(int *o) { *o = *o + 0; }
void h7(int *o) { *o = *o + 0; }
void h8(int *o) { *o = *o + 0; }
void h9(int *o) { *o = *o + 0; }
void h11(int *o) { *o = *o + 0; }
int f(int *o, int b) { if (b) { h0(o); } else { h5(o); } h8(o); h6(o); return *o; }
