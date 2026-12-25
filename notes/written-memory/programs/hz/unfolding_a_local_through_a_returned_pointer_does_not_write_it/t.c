unsigned char *id(unsigned char *q);
int f(void)
{
	unsigned char a[4];
	unsigned char *q = id(a);
	return q[1];
}
