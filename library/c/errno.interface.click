// This contract exposes the address without granting access to the cell.
int32* __errno_location() {
    ensures result != 0;
}
