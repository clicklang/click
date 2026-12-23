#include <signal.h>
#include <unistd.h>
static void al(int s) { (void)!write(1, "claim: terminates; still looping\n", 33); _exit(3); }
int main(void) { signal(SIGALRM, al); alarm(3); int r = f(); printf("claim: terminates; returned %d\n", r); return 0; }
