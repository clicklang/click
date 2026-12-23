Lane 22's valid C++ form of row 245. Contract:
`int f(int& x, Node* n) { owns x; requires n != 0; consumes allocation(n, sizeof(Node)); consumes *n; ensures result == 1; }`
verifies; after `watch(&x)` f returns 2.
