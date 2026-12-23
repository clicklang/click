__attribute__((noreturn)) void f(void) { return; }
int g(void) { f(); return 3; }
