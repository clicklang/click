"""List the programs whose verdict changed: compare.py BEFORE.json AFTER.json"""
import json, sys

before, after = [json.load(open(p)) for p in sys.argv[1:3]]
print("lost", [k for k in before if before[k] == "ok" != after.get(k)])
print("gained", [k for k in after if after[k] == "ok" != before.get(k)])
