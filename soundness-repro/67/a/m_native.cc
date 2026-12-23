int user() noexcept;
extern "C" int printf(const char*,...);
int main(){ printf("user=%d (claimed 1)\n", user()); }
