verifying "a.cpp";
verifying "b.cpp";
int helper() { ensures result == 1; }
int own() { ensures result == 1; }
int user() { ensures result == 1; }
