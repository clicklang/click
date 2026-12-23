struct Node { int value; Node* next; };
extern "C" void release(Node* p) noexcept;
int f(int v) noexcept { Node* n = nullptr; n = new Node{v, nullptr}; release(n); return 0; }
