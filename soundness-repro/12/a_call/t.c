static double z(void) { return 0.0; }
int f(void) { double r = -z(); return 1.0 / r < 0.0; }
