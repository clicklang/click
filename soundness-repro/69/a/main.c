int main(void){ int bad=0; for(int i=0;i<20000;i++){ struct channel c; int data=1; run(&c,&data); if(data==7) bad++; } printf("unowned data[0] written in %d of 20000\n",bad); }
