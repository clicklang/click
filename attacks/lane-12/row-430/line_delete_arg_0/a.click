verifying "line_delete_arg_0.cpp";
Node* make(int32 v) {
    ensures result != 0;
    ensures aligned(result, 8);
    produces allocation(result, sizeof(Node));
    produces *result;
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
