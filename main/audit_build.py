# Audit the actual Lean source and Lake transcript, including every #print axioms.
import argparse
from pathlib import Path
import re

base = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument('--log', type=Path, default=base/'logs'/'lean-build.log')
args = parser.parse_args()
text = args.log.read_text(encoding='utf-8-sig')
if 'Build completed successfully.' not in text:
    raise SystemExit('No successful build marker')
if re.search(r'(?im)^(?:error|warning):', text):
    raise SystemExit('Warning or error in build log')
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
results={}
for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text):
    ax={a.strip() for a in axioms.split(',') if a.strip()}
    if ax-allowed: raise SystemExit(f'{name}: unexpected axioms {ax-allowed}')
    results[name]=ax
for name in re.findall(r"'([^']+)' does not depend on any axioms",text):results.setdefault(name,set())
expected=[]
for p in sorted((base/'lean').glob('*.lean')):
    src=p.read_text(encoding='utf-8-sig')
    src=re.sub(r'/\-[\s\S]*?\-/|--[^\n]*','',src)
    if re.search(r'\b(?:sorry|admit|native_decide|sorryAx|axiom|unsafe)\b',src):
        raise SystemExit(f'{p.name}: disallowed proof construct')
    ns=''
    for line in src.splitlines():
        if m:=re.fullmatch(r'namespace\s+(\S+)',line.strip()): ns=m[1]+'.'
        if m:=re.fullmatch(r'#print axioms\s+(\S+)',line.strip()):
            name=m[1]; expected.append(name if '.' in name else ns+name)
missing=set(expected)-results.keys()
if missing: raise SystemExit(f'Missing checks: {sorted(missing)}')
print(f'{len(set(expected))} audited declarations; {len(list((base/"lean").glob("*.lean")))} Lean source files')
for name in sorted(set(expected)): print(name,', '.join(sorted(results[name])))
