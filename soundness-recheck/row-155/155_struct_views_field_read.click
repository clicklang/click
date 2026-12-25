verifying "155_struct_views_field_read.c";
int32 h(struct s* p) { views *p; ensures result == 1; }
int32 f() { ensures result == 1; }
