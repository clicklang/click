verifying "a.c";
theorem sz() { ensures sizeof(struct s) == 4u64 by { close(); } }
