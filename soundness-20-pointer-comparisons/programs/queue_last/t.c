struct nd { struct nd *next; }; struct q { struct nd *head; struct nd *tail; };
int f(struct q *q) { return q->head == q->tail; }
