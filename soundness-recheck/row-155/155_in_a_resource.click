verifying "155_in_a_resource.c";
resource c(p: struct s*) { owns *p; }
int32 h(struct s* p) { owns c(p); ensures 0 == 0; } by { unfold(c(p)); step(); step(); fold(c(p)); }
