verifying "t.cpp";
int pick<T>(int x) { ensures result == 1; }
template<class T> int Cell<T>::kind() const { ensures result == 1; }
int caller(const Cell<int>& c) { ensures result == 1; }
