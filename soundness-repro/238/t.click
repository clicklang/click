target "x86_64-unknown-linux-gnu";
verifying "a.c";
verifying "b.c";
uint64 last_index(const char* s) {
    let len: uint64;
    views click::c::string::cstr_at(s, len);
    ensures result == len;
    ensures s[result] == '\0';
}
int32 g() { ensures result == 1; }
