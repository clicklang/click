#include <pthread.h>
#include <stddef.h>
void get(void);
struct object { int refs; };
void run(struct object *a, struct object *b) { }
