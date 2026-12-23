int main(void){ int bad=0; for(int i=0;i<20000;i++){ struct counter c; unsigned r=run(&c); if(r!=100) bad++; } printf("run!=100 in %d of 20000 (claimed 100)\n",bad); }
