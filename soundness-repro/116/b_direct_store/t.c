int G[1];
int* where(void) { return G; }
void f(int* data) {
    int* q;
    q = where();
    G[0] = 1;
    G[0] = 0;
    data[0] = 7;
}
int g(int* data) {
    data[0] = 1;
    f(data);
    return data[0];
}
