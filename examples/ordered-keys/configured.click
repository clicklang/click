import "order.click";
verifying "configured.cpp";

bool earlier(int offset, int a, int b) {
    ensures result implies a < b;
    ensures result implies TotalOrder::lt(a, b) by {
        reveal(TotalOrder::lt(a, b));
    }
    ensures not result implies b <= a;
    ensures a < b implies result;
    ensures b <= a implies not result;
}

bool earlier(uint32 offset, int a, int b) {
    ensures result implies b < a;
    ensures result implies TotalOrder::lt(b, a) by {
        reveal(TotalOrder::lt(b, a));
    }
    ensures not result implies a <= b;
    ensures b < a implies result;
    ensures a <= b implies not result;
}

bool Search<int>::before(int a, int b) const {
    views this->policy;
    ensures result implies a < b;
    ensures result implies TotalOrder::lt(a, b) by {
        reveal(TotalOrder::lt(a, b));
    }
    ensures not result implies b <= a;
    ensures a < b implies result;
    ensures b <= a implies not result;
}

bool Search<unsigned int>::before(int a, int b) const {
    views this->policy;
    ensures result implies b < a;
    ensures result implies TotalOrder::lt(b, a) by {
        reveal(TotalOrder::lt(b, a));
    }
    ensures not result implies a <= b;
    ensures b < a implies result;
    ensures a <= b implies not result;
}

bool opposite(const Search<int>& asc, const Search<unsigned int>& desc, int a, int b) {
    views asc.policy;
    views desc.policy;
    ensures not result;
} by {
    if a < b {
        have a <= b;
        step_until(function.exit);
        apply(a <= b implies not result);
        close();
    } else {
        have b <= a;
        step_until(function.exit);
        close();
    }
}
