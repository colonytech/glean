"""Wall time includes startup, diagnostics and shutdown. Alternate run order."""
import json, os, platform, statistics, tempfile
import subprocess as sp
from pathlib import Path
from time import perf_counter_ns as now

root = Path(__file__).resolve().parents[1]
os.chdir(root)
lean = Path(sp.check_output(['lean','--print-prefix'],text=True).strip())/'bin/lean'
glean = root/'.build/toolchain/bin/glean'
env = dict(os.environ, LEAN_PATH=str(root/'.build/lean'))
rounds = int(os.environ.get('ROUNDS','5'))
count = int(os.environ.get('EDITS','12'))
assert rounds > 0 and count > 0

def invoke(cmd, data=None, code=0):
    p = sp.run(cmd, env=env, capture_output=True, input=data, timeout=180)
    if p.returncode != code:
        raise RuntimeError((cmd, p.returncode, p.stdout[-500:], p.stderr[-500:]))
    return p.stdout

def measure(a, b):
    rows = [[], []]
    for k in range(rounds):
        for i in (k%2, 1-k%2):
            start = now()
            (a,b)[i]()
            rows[i].append(round((now()-start)/1e6,3))
    med = [statistics.median(r) for r in rows]
    return dict(lean_ms=rows[0], glean_ms=rows[1], median_ms=med, ratio=round(med[0]/med[1],2))

def bench(work):
    src = (root/'proofs/lean/model.lean').read_text().split('#print axioms')[0]
    prefix = src + '\nend Glean\ntheorem trial : '
    revisions, commands = [], []
    for i in range(count):
        body = f'{i} + 1 = {i + 1 + int(i%3==2)} := rfl\n'
        revisions.append((prefix + body, int(i%3==2)))
        if i == 0:
            commands.append(dict(op='check',text=prefix+body))
        else:
            commands.append(dict(op='edit',start=len(prefix),stop=len(revisions[i-1][0]),text=body))
    payload = ''.join(json.dumps(x)+'\n' for x in commands).encode()
    def fresh():
        for text, code in revisions:
            invoke([lean,'--json','--stdin','Trial.lean'],text.encode(),code)
    def resident():
        response = invoke([glean,'--session','Trial.lean'],payload)
        answers = [json.loads(s)['accepted'] for s in response.splitlines()]
        assert answers == [not code for _,code in revisions]
    files = []
    for i in range(8):
        f = work/f'Independent{i}.lean'
        f.write_text(f'import Lean\nprivate def i := {i}\nexample : i + 1 = {i+1} := rfl\n')
        files.append(f)
    def one(): invoke([lean,files[0]])
    def single(): invoke([glean,files[0]])
    def batch(): invoke([glean,'--batch',*files])
    def serial():
        for file in files: invoke([lean,file])
    one()
    single()
    result = dict(platform=platform.system(), machine=platform.machine(),
        version=invoke([lean,'--version']).decode().strip(), rounds=rounds, revisions=count,
        accepted=sum(1 for _,c in revisions if c==0), files=len(files))
    for name,a,b in [('single',one,single),('batch',serial,batch),('session',fresh,resident)]:
        result[name] = measure(a,b)
        print(name,result[name],flush=True)
    (root/'.build/bench.json').write_text(json.dumps(result,indent=2)+'\n')

with tempfile.TemporaryDirectory(dir=root/'.build') as d:
    bench(Path(d))
