#include <unistd.h>
static int32 spin(int32 x){ for(;;) sleep(1); return 1; }
int main(void){ struct ops o={spin}; alarm(3); puts("calling run with a looping step (SIGALRM=did not return)"); fflush(stdout); printf("returned %d\n", run(&o,0)); }
