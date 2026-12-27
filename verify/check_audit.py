"""Check the declaration list and the exact set of allowed axioms."""
import re
from pathlib import Path

lean = Path(__file__).resolve().parents[1] / 'lean'
names = re.findall(r'^#print axioms (\S+)', (lean/'audit.lean').read_text(), re.M)
lines = (lean/'audit.log').read_text().splitlines()
if not names or len(names) != len(set(names)) or len(names) != len(lines):
    raise SystemExit("Audit is incomplete or contains duplicates")
for name,line in zip(names,lines):
    match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
    if (not match or match[1]!=name or
            set(match[2].split(', '))-{'propext','Quot.sound','Classical.choice'}):
        raise SystemExit(line)
print(f"{len(names)} declarations checked. Only propext, Quot.sound, Classical.choice.")
