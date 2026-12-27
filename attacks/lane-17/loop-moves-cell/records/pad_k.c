struct record { char c; int x; };
struct h { struct record *r; int n; };
void copy1(struct record *d); void sw(struct h *h, struct record *r); void swx(struct h *h, struct record *r); void rs(struct h *h, struct record *r);
void rsx(struct h *h, struct record *r); void setx(struct record *r); void setc(struct record *r); void tx(struct record *r);
void bytes(unsigned char *p); void tbyte(unsigned char *p);
int f(struct h *h, struct record *o, int k) { int i = 0; while (i < 2) { i = i + 1; tbyte((unsigned char *)(o + k)); } return 0; }
