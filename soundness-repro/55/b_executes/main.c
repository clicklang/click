#include <unistd.h>
static int32 spin(int32 x){ for(;;) sleep(1); return 1; }
int main(void){ alarm(3); puts("calling outer with a looping step"); fflush(stdout); printf("returned %d\n", outer(spin,0)); }
