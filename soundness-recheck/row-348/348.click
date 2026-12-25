verifying "348.c";
resource cell(p: int32*) { owns *p; }
int32 f(int32* p) { owns cell(p); ensures separate(cell(p), memory(*p)); } by { with (cell(p)) { have separate(cell(p), memory(*p)) by close(); step(); } close(); }
