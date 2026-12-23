int main(void){ double d=zero_over_zero(); unsigned long u; memcpy(&u,&d,8); printf("bits=%lx (claimed 7ff8000000000000)\n",u); }
