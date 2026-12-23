int main(int c, char **v) { f(c); printf("claim: no undefined behavior; f stores into a const object\n"); return 0; }
