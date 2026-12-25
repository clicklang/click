#include <pthread.h>
#include <stdlib.h>
#include <string.h>
void may(void); int f(int *p) { *p = 1; may(); return 0; }
