struct rc { char c; int x; };
void cp(rc &d);
void f(unsigned char *o) { cp(*(rc *)(void *)o); }
