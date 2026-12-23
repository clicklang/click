int size(void) { return sizeof('a' + 0); }
int wrap(void) { __typeof__('a' + 0) x = 300; return x; }
