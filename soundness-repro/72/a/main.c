int main(void){ int o=0,q=0; struct h h={&o}; printf("caller=%d (claimed 1)\n", caller(&h,&q)); }
