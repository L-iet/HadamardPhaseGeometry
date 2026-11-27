# SPDX-License-Identifier: Apache-2.0
"""Audit the actual axiom closure of all compared supporting declarations."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,re,subprocess
ROOT=Path(__file__).resolve().parents[1]
def main():
    config=json.loads((ROOT/'comparator.json').read_text())
    names=config['theorem_names']+config.get('definition_names',[])
    if not names:raise SystemExit('No targets')
    audit=ROOT/'.lake/Audit.lean'
    audit.write_text('module\nimport Solution\n'+'\n'.join('#print axioms '+n for n in names)+'\n',encoding='utf-8')
    r=subprocess.run(['lake','env','lean',str(audit)],cwd=ROOT,capture_output=True,text=True,encoding='utf-8')
    (ROOT/'.lake/axioms.log').write_text(r.stdout+r.stderr,encoding='utf-8')
    if r.returncode:raise SystemExit(r.stdout+r.stderr)
    profiles={n:[x.strip() for x in xs.split(',') if x.strip()] for n,xs in re.findall(
        r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",r.stdout)}
    for name in re.findall(r"'([^']+)' does not depend on any axioms",r.stdout):profiles[name]=[]
    if set(profiles)!=set(names):raise SystemExit('Incomplete axiom audit coverage')
    if set(x for xs in profiles.values() for x in xs)-{'propext','Quot.sound','Classical.choice'}:
        raise SystemExit('Nonstandard proof axioms')
    data={'checkedAtUTC':datetime.now(timezone.utc).isoformat(),'status':'passed',
          'declarations':profiles,'scope':'Compared first-stage declarations, not all paper claims'}
    snapshot=ROOT/'submission/proof-hashes.json'
    if snapshot.exists():
        hashes=json.loads(snapshot.read_text(encoding='utf-8'))
        if all((ROOT/n).is_file() and hashlib.sha256((ROOT/n).read_bytes().replace(b'\r\n',b'\n')).hexdigest()==h for n,h in hashes.items()):
            data['proofHashes']=hashes
    (ROOT/'submission/axioms.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(data,indent=2))
if __name__=='__main__':main()
