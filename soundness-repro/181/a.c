#define WRITE_ONCE(x, value) ({ typeof(x) __value = (value); (*(volatile typeof(x) *)&(x)) = __value; __value; })
#define rcu_assign_pointer(p, v) ({ typeof(p) __value = (v); WRITE_ONCE(p, __value); })
int f(void) { int a = 1; int b = 2; int *p = &a; int *q = &b; rcu_assign_pointer(p, q); if (p == q) return 1; return 0; }
