int f(void) { int x = 0; int y = ({ x = 5; 1; }); return y + x; }
