int s; int t;
void unlock(void); void lock(void);
int f(int n) { if (n) { unlock(); lock(); } else { t = 2; } return s; }
