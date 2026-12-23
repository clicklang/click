#include "a/x.h"
#undef V
#define V 5
#include "y.h"
int f(void) { return V; }
