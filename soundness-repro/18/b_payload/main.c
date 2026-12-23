int main(void){ unsigned long u=0x7ff8000000000123ul; double d; memcpy(&d,&u,8); d=add_one(d); memcpy(&u,&d,8); printf("bits=%lx (claimed 7ff8000000000000)\n",u); }
