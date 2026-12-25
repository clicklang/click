#include <pthread.h>
#include <stdlib.h>
#include <string.h>
void may(int *p); int f(int *p) { *p = 1; may(p); return 0; }
