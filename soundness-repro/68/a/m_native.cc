struct Mid { virtual int area() const noexcept { return 5; } };
int own(const Mid& m) noexcept;
struct Leaf : Mid { int area() const noexcept override { return 3; } };
int user(const Leaf&) noexcept;
extern "C" int printf(const char*,...);
int main(){ Leaf l; printf("user=%d (claimed 5)\n", user(l)); }
