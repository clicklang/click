int main(){ Outer<Shape>::Bad b; printf("caller=%d (claimed >0)\n", caller(b,3)); }
