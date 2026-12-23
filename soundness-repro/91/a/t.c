int size(void) { return sizeof('a'); }
int wrap(void) { __typeof__('a') x = 300; return x; }
