int first(const unsigned char *s) { return s[3]; }
int run(void) { unsigned char tmp[12]; tmp[0] = 0; tmp[1] = 0; tmp[2] = 0; tmp[3] = 0; return first(tmp); }
