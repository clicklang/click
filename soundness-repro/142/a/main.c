#include <signal.h>
#include <unistd.h>
static void al(int s) { (void)!write(1, "claim: returns; still running\n", 30); _exit(3); }
int ap(int (*g)(int), int x) { return g(x); }
int main(void) { signal(SIGALRM, al); alarm(3); printf("claim: returns; running\n"); fflush(stdout); printf("got %d\n", inc(1)); return 0; }
