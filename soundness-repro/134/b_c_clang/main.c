#include <signal.h>
#include <unistd.h>
static void al(int s) { (void)!write(1, "claim: never returns, or 4; still looping\n", 42); _exit(3); }
int main(void) { signal(SIGALRM, al); alarm(3); printf("claim: never returns, or 4; got %d\n", f(1)); return 0; }
