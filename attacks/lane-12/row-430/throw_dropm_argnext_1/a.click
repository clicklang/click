verifying "throw_dropm_argnext_1.cpp";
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
int32 fail(bool t) throws int32 {
    ensures not t;
    exceptional ensures t;
}
int32 f(bool t) {
    ensures true;
} by {
    step();
    step();
    step();
    step();
    step();
    loop {
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
        maintain by {
            step_until(call(fail, 0).entry);
            outcomes {
                returned => {
                    step();
                    close();
                }
                threw(x) => { }
            }
        }
        otherwise {
            finish();
            step_until(function.exit);
            close();
        }
    }
    step_until(function.exit);
    close();
}
