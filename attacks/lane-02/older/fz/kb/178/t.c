void take(int *o); void give(int *o);
int f(int *o) { take(o); give(o); return *o; }
