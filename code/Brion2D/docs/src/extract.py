import re,sys,json,os
base='/home/claude/brion/Brion2D/'
files=['Polygon.lean','DiffVal.lean','GenFun.lean','Brion.lean','Complement.lean','RealPolygon.lean','Formal.lean','Mu.lean','FormalInt.lean','ExpEM.lean','EM.lean','Pick.lean','Boundary.lean','Unimodular.lean','Example.lean']
src={f:open(base+f).read().split('\n') for f in files}
def find(name):
    # name like 'Polygon.brion' or 'det'; search for decl keyword followed by last component
    short=name.split('.')[-1]
    pat=re.compile(r'^(?:protected |private )?(theorem|lemma|def|abbrev|structure|instance)\s+(?:[\w.]*\.)?'+re.escape(short)+r'(\s|$|\b)')
    hits=[]
    for f in files:
        L=src[f]
        for i,l in enumerate(L):
            if pat.match(l):
                hits.append((f,i))
    return hits
def grab(f,i):
    L=src[f]
    # include preceding docstring
    j=i
    if j>0 and L[j-1].strip().endswith('-/'):
        k=j-1
        while not L[k].lstrip().startswith('/--'): k-=1
        j=k
    out=[]
    k=i
    kind=L[i].split()[0]
    while True:
        line=L[k]
        if kind in ('structure',):
            out.append(line)
            if k>i and line.strip()=='' : out.pop(); break
            k+=1; continue
        m=line.find(':= by')
        if m>=0:
            out.append(line[:m].rstrip()+' := …'); break
        if kind in ('theorem','lemma') and ':=' in line:
            m=line.find(':=')
            out.append(line[:m].rstrip()+' := …'); break
        if kind in ('def','abbrev') and ':=' in line:
            out.append(line)
            # definition body: keep up to blank line
            k+=1
            while k<len(L) and L[k].strip()!='' and not re.match(r'^(theorem|lemma|def|abbrev|/--|@\[|section|end|namespace|open|variable|instance)',L[k]):
                out.append(L[k]); k+=1
            break
        if line.rstrip().endswith(':=') :
            out.append(line+' …') ; break
        out.append(line)
        if line.rstrip().endswith(' where'):
            k+=1
            while k<len(L) and L[k].strip()!='' and L[k].startswith('  '):
                out.append(L[k]); k+=1
            break
        k+=1
    return f, i+1, L[j:i]+out
names=sys.argv[1:]
res={}
for n in names:
    h=find(n)
    if not h: print('MISSING',n,file=sys.stderr); continue
    f,i=h[0]
    if len(h)>1:
        # prefer file hint
        pass
    ff,line,txt=grab(f,i)
    res[n]=(ff,line,'\n'.join(txt))
json.dump(res,open('/home/claude/writeup/decls.json','w'),ensure_ascii=False,indent=1)
print(len(res))
