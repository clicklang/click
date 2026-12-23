int main(void){ int o=0,q=0; struct h h={&o}; printf("f returns normally: %d (claimed 0==1)\n", f(&h,&q,&o)); }
