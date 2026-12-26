#include <string.h>
int f(int *o, unsigned char *s) { unsigned char *d = (unsigned char *)(void *)o; d[0] = s[0]; d[1] = s[1]; d[2] = s[2]; d[3] = s[3]; return *o; }
