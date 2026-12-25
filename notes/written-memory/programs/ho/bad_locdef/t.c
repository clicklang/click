#include <pthread.h>
#include <stdlib.h>
#include <string.h>
void may(void); int f(int *p) { may(); *p = 1; return 0; }
