#include <csignal>
#include <unistd.h>
static void al(int) { (void)!write(1, "claim: never returns, or 2; still looping\n", 42); _exit(3); }
int main(int argc, char**){ signal(SIGALRM, al); alarm(3); printf("claim: never returns, or 2; got %d\n", f(3 + argc)); }
