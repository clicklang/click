import "order.click";
verifying "boolean.cpp";

contract bool LessKey(int a, int b) {
    ensures result implies TotalOrder::lt(a, b);
    ensures not result implies not TotalOrder::lt(a, b);
}

bool less_key(int a, int b) {
    ensures result implies TotalOrder::lt(a, b) by { reveal(TotalOrder::lt(a, b)); }
    ensures not result implies not TotalOrder::lt(a, b) by { reveal(TotalOrder::lt(a, b)); }
}

theorem comparison() {
    ensures LessKey(&less_key) by {
        reveal(LessKey(&less_key));
        close();
    }
}

bool precedes(bool (*lt)(int, int), int pivot, int target) {
    requires LessKey(lt);
    ensures result implies TotalOrder::lt(pivot, target);
    ensures not result implies not TotalOrder::lt(pivot, target);
}

bool caller(int pivot, int target) {
    ensures forall (k: int32) {
        not TotalOrder::lt(pivot, k) and result implies k != target
    };
} by {
    apply(comparison());
    step_until(function.exit);
    intro(earlier) {
        intro() {
            apply(result implies TotalOrder::lt(pivot, target));
            apply(prefix(earlier, pivot, target));
            close();
        }
    }
}

theorem tied_keys(a: int32, b: int32, ab: Bool, ba: Bool) {
    requires not ab implies not TotalOrder::lt(a, b);
    requires not ba implies not TotalOrder::lt(b, a);
    requires not ab;
    requires not ba;
    ensures a == b by {
        apply(not ab implies not TotalOrder::lt(a, b));
        apply(not ba implies not TotalOrder::lt(b, a));
        apply(TotalOrder::total(a, b));
        close();
    }
}
