verifying "printbuf.c";

struct printbuf *printbuf_new() {
    if result != 0 {
        produces allocation(result, sizeof(struct printbuf));
        produces *result;
        produces allocation(result->buf, 32);
        produces uninitialized(result->buf[0..32]);
    }
    ensures result != 0 implies result->size == 32;
    ensures result != 0 implies result->bpos == 0;
    ensures result != 0 implies result->buf[0] == '\0';
}
