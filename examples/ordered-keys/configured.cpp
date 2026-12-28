bool earlier(int offset, int a, int b) noexcept {
    return a < b;
}

bool earlier(unsigned offset, int a, int b) noexcept {
    return b < a;
}

template<class T>
concept KeyOrder = requires(T policy, int a, int b) {
    { earlier(policy, a, b) } noexcept;
};

template<KeyOrder T> struct Search {
    T policy;
    bool before(int a, int b) const noexcept {
        return earlier(policy, a, b);
    }
};

bool opposite(const Search<int>& asc, const Search<unsigned>& desc, int a, int b) noexcept {
    return asc.before(a, b) && desc.before(a, b);
}
