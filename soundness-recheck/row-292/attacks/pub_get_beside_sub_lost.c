#include <pthread.h>
#include <stdatomic.h>
void get(void);
struct ch { atomic_int ready; };
void run(struct ch *c, struct ch *d) { get(); }
