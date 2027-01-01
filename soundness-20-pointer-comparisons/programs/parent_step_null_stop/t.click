verifying "t.c";
int32 f(struct t* n, struct t* stop) { views *n; requires stop == 0; ensures result == 0 or result == 1; }
