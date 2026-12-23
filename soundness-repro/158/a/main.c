#include <sys/resource.h>
int main(void) { printf("claim: no null dereference when malloc fails\n"); fflush(stdout); struct rlimit l = {1<<20, 1<<20}; setrlimit(RLIMIT_AS, &l); while (malloc(4)) ; top(0); printf("got here\n"); return 0; }
