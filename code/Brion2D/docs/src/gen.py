import textwrap
def wrap(txt,w=98):
    out=[]
    for line in txt.split('\n'):
        if len(line)<=w: out.append(line); continue
        ind=len(line)-len(line.lstrip())
        parts=textwrap.wrap(line,width=w,subsequent_indent=' '*(ind+4),break_long_words=False,break_on_hyphens=False,drop_whitespace=True)
        out.extend(parts)
    return '\n'.join(out)
import json,re
d=json.load(open('decls.json'))
t=open('template.tex').read()
t=t.replace(r'\mu(\t(\p,\f))',r'\mu(\mathfrak t(\p,\f))').replace(r'\mu(\t(\p,v))',r'\mu(\mathfrak t(\p,v))')
missing=[]
def rep(m):
    n=m.group(1)
    if n not in d: missing.append(n); return '% missing '+n
    f,line,txt=d[n]
    return '\\noindent{\\footnotesize\\texttt{Brion2D/%s}, line %d:}\n\\begin{lean}\n%s\n\\end{lean}\n' % (f,line,wrap(txt))
t=re.sub(r'%%LEAN:([^%]+)%%',rep,t)
chk=wrap(open('checks.txt').read().rstrip())
t=t.replace('%%CHECKS%%','\\begin{lean}\n'+chk+'\n\\end{lean}')
open('Brion2D-writeup.tex','w').write(t)
print('missing',missing)
