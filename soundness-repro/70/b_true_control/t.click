verifying "t.cpp";
G::G(int32* q) { owns *this; ensures this->s == q; ensures this->o == q; }
G::~G() { owns *this; owns this->o[0..1]; views this->s[0..1]; ensures this->o[0] == old(this->s[0]); ensures this->o == old(this->o); }
int32 f(int32& r) { owns r; ensures r == 42; }
