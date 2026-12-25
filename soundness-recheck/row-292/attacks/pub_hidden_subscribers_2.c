#include <pthread.h>
#include <stdatomic.h>
void get(void);
struct ch { atomic_int ready; };
void run(void) { }
