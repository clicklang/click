#define main click_main__
int count_down(int n, int flag) {
    while (n >= 0) {
        if (flag == 0) { n = n; }
        else { n = n; }
        n--;
    }
    return n;
}

#undef main
#include <stdio.h>
#include <signal.h>
#include <setjmp.h>
#include <unistd.h>
static sigjmp_buf J; static void h(int s){siglongjmp(J,1);}
#define T(...) if(!sigsetjmp(J,1)){ printf("%lld\n",(long long)count_down(__VA_ARGS__)); } else puts("UB");
int main(void){signal(SIGILL,h);signal(SIGFPE,h);signal(SIGTRAP,h);signal(SIGSEGV,h);alarm(2);
T((int)2147483646L,(int)2L)
T((int)0L,(int)-2L)
T((int)1L,(int)-2147483647L)
T((int)1L,(int)-1L)
T((int)2147483646L,(int)3L)
T((int)2147483647L,(int)2147483646L)
T((int)2147483646L,(int)2147483646L)
T((int)2L,(int)-2L)
T((int)1L,(int)2147483646L)
T((int)2L,(int)1L)
T((int)0L,(int)3L)
T((int)3L,(int)2L)
T((int)0L,(int)1L)
T((int)2147483647L,(int)2L)
T((int)2147483646L,(int)-2147483648L)
T((int)3L,(int)-1L)
T((int)0L,(int)-2147483647L)
T((int)2147483647L,(int)-2147483647L)
T((int)3L,(int)2147483647L)
T((int)0L,(int)2147483647L)
T((int)3L,(int)3L)
T((int)0L,(int)0L)
T((int)2147483647L,(int)3L)
T((int)1L,(int)1L)
T((int)2147483646L,(int)1L)
T((int)2L,(int)3L)
T((int)2147483646L,(int)-2147483647L)
T((int)3L,(int)2147483646L)
T((int)2147483647L,(int)1L)
T((int)2L,(int)2147483647L)
T((int)2147483647L,(int)-2L)
T((int)2147483646L,(int)2147483647L)
T((int)2L,(int)-2147483647L)
T((int)0L,(int)-1L)
T((int)2L,(int)-2147483648L)
T((int)3L,(int)-2L)
T((int)1L,(int)3L)
T((int)3L,(int)-2147483647L)
T((int)2L,(int)-1L)
T((int)2L,(int)2147483646L)
T((int)2147483647L,(int)2147483647L)
T((int)0L,(int)2L)
T((int)1L,(int)2L)
T((int)1L,(int)0L)
T((int)1L,(int)-2L)
T((int)2147483646L,(int)-2L)
T((int)3L,(int)1L)
T((int)3L,(int)-2147483648L)
T((int)2L,(int)0L)
T((int)1L,(int)2147483647L)
T((int)2147483647L,(int)-2147483648L)
T((int)0L,(int)-2147483648L)
T((int)1L,(int)-2147483648L)
T((int)2147483647L,(int)-1L)
T((int)2147483646L,(int)0L)
T((int)2147483646L,(int)-1L)
T((int)0L,(int)2147483646L)
T((int)3L,(int)0L)
T((int)2147483647L,(int)0L)
T((int)2L,(int)2L)
return 0;}
