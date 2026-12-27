# Compare scaling tests' in o and 'overlap clustering numbers are in' in o: t=o
        elif isinstance(o,dict): [walk(v) for v in o.values()]
        elif isinstance(o,list): [walk(v) for v in o]
    walk(json.loads(l))
i=t.index('Title: Compare'); s=t[i+7:t.index('
