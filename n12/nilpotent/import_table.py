"""Refresh the finite list of normal forms from pinned arXiv v3's LaTeX Table 10."""
from pathlib import Path
import hashlib,io,json,re,tarfile,urllib.request

HERE=Path(__file__).resolve().parent
URL='https://arxiv.org/src/2205.09741v3'
NAME='classification-of-4-vectors-in-an-8-dimensional-space.tex'


def main():
    with urllib.request.urlopen(URL,timeout=40) as resp:
        raw=resp.read()
    with tarfile.open(fileobj=io.BytesIO(raw)) as tar:
        tex=tar.extractfile(NAME).read()
    source=tex.decode('utf8').split(r'\label{table:nnForms}',1)[1]
    prefix,suffix=source.split('94&',1)
    lines=prefix.splitlines()+['94&'+suffix.splitlines()[0]]
    rows=[]
    row=re.compile(r'^\s*(\d+)&\s*\\ch(\d+)\s*&\s*\$(.*?)\$\s*&\s*(\d+)')
    for line in lines:
        match=row.match(line)
        if match is None: continue
        idx,characteristic,terms,dimension=match.groups()
        entries=re.findall(r'([+-]?)(\d*)e_\{(\d{4})\}',terms)
        reconstructed=''.join(s+c+'e_{'+w+'}' for s,c,w in entries)
        assert reconstructed==terms,(idx,terms)
        rows.append(dict(id=int(idx),characteristic=characteristic,source_dimension=int(dimension),
                         terms=[[(-1 if s=='-' else 1)*int(c or '1'),w] for s,c,w in entries]))
    assert [r['id'] for r in rows]==list(range(1,95))
    (HERE/'nilpotent_normal_forms.json').write_text(json.dumps(rows,separators=(',',':')),encoding='utf8')
    print('source',URL,'tex sha256',hashlib.sha256(tex).hexdigest(),'normal forms',len(rows))
if __name__=='__main__': main()
