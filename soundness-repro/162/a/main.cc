#include <csignal>
#include <unistd.h>
static void al(int) { (void)!write(1, "claim: returns; still running\n", 30); _exit(3); }
int main(){ signal(SIGALRM, al); alarm(3); Cell<long> a; Cell<int> b; printf("claim: returns; running\n"); fflush(stdout); printf("got %d\n", pick(a, b)); }
