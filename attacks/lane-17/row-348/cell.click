verifying "cell.c";
resource cell(p: int32*) { owns *p; }
void f(int32* p) {
    owns cell(p);
} by {
    with (cell(p)) { have separate(cell(p), memory(*p)) by close(); step(); }
    have separate(cell(p), memory(*p)) by close();
    step();
    close();
}
