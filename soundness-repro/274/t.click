verifying "t.cpp";
Restore::Restore(int32* slot) {
    owns this->pointer; owns this->saved; owns slot[0..1];
    ensures this->pointer == slot; ensures this->saved == old(slot[0]); ensures slot[0] == 9;
    ensures separate(memory(*this), memory(this->pointer[0..1]));
}
Restore::~Restore() {
    requires separate(memory(*this), memory(this->pointer[0..1]));
    owns this->pointer; owns this->saved; owns this->pointer[0..1];
    ensures this->pointer == old(this->pointer); ensures this->saved == old(this->saved); ensures this->pointer[0] == old(this->saved);
}
int32 f(int32& value, int32 n) throws int32 { owns value; ensures n > 5 implies result == 9; exceptional ensures true; }
