int apply(int (*f)(int), int n);
int cb(int n) { return apply(&cb, n); }
int top(void) { return cb(3); }
