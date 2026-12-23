verifying "a.c";
int f(int n) { requires n >= 1 and n <= 9; ensures result == 1; } by {
 step(); step(); step(); step(); step(); step();
 loop { decreases n - i; invariant i >= 0; invariant i <= n; invariant p != 0; }
}
