static int helper() noexcept { return 1; }
int own() noexcept { return helper(); }
