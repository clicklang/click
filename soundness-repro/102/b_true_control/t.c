struct s { int a, b; };
static const struct s v[2] = { [0] = {1, 2}, [0] = {3, 0} };
int global_table(void) { return v[0].b; }
int local_matrix(void) {
    struct s m[2][2] = { [0] = {{1, 2}, {3, 4}}, [0] = {{5, 6}, {0, 0}} };
    return m[0][1].b;
}
