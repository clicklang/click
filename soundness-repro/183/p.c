int g[4];
int pick(int c, int i)
{
	int *p = &g[i];
	if (c > 0)
		g[2] = 9;
	else
		*p = 2;
	return p[1];
}
