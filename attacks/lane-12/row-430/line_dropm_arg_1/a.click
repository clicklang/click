verifying "line_dropm_arg_1.cpp";
Node* make(int32 v) {
    ensures result != 0;
    ensures aligned(result, 8);
    produces allocation(result, sizeof(Node));
    produces *result;
}
void drop(Node* n) {
    requires n != 0;
    consumes allocation(n, sizeof(Node));
    consumes *n;
}
int32 isnull(Node* p) {
    ensures true;
}
int32 f(bool t) {
    ensures true;
} by {
    step_until(function.exit);
    close();
}
