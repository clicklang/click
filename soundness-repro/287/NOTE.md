As a C unit in click.project.json with /usr/bin/gcc, `int32 f() { ensures result == 2; }`
verifies after `click capture`; an ordinary gcc build returns 1. Reported by lane 4, not re-run here.
