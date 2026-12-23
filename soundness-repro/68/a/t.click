verifying "a.cpp";
verifying "b.cpp";
int Mid::area() const { ensures result == 5; }
int own(const Mid& m) { ensures result == 5; }
int user(const Leaf& l) { ensures result == 5; }
