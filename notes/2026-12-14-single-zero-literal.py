"""Literal DAG controls for C074, m = 0 and physical r >= 2.
No symbolic operators or rewrites except grouped contractions K and U.
Each K power is an application chain. Every prescribed appender is built.
The full control is a closed K,U tree applied to two kinds of inert name.
"""
from functools import lru_cache
from array import array
import sys

K, U, X, Y, Z = range(5)
LEAVES = 5
CAP_NODES = 220_000
CAP_DYNAMIC = 5_000_000
CAP_STACK = 120_000
CAP_EXECUTED = 3_000_000
CAP_EXPANDED = 10_000_000_000

class Unknown(Exception):
    pass

def check(w, r, full=True):
    J = w.count('L')
    D = w.count('D')
    d = J - D
    assert set(w) == {'L','D'} and r >= 2 and d > 0
    assert all(s.count('L') >= s.count('D') for s in (w[:i] for i in range(len(w)+1)))
    k = len(w)-len(w.rstrip('L'))
    u = w[:w.rfind('DD')+2] if 'DD' in w else ''
    v = w[len(u):].replace('LD','B').replace('L','A')
    assert v.startswith('A') and 'D' not in v
    P = J*r + D
    lam = 1 if k else 2
    print('word', w, 'r', r, 'v', v, 'k',k,'d',d, flush=True)

    # Hash-cons input nodes. No shortcut for K padding in the evaluator.
    nodes = [None]*LEAVES
    @lru_cache(None)
    def app(a,b):
        if len(nodes) >= CAP_NODES: raise Unknown(('node cap',len(nodes)))
        nodes.append((a,b))
        return len(nodes)-1
    def call(a,*xs):
        for x in xs:a=app(a,x)
        return a
    def pad(n,a):
        assert n>=0
        for _ in range(n):a=app(K,a)
        return a
    def f(a): return pad(lam,a)
    def rho(a,x,word=w):
        for s in word:
            x = app(a,x) if s=='L' else app(x,a)
        return x
    def W(a,b):return call(U,a,b)
    def chain(stages,b):
        for a in reversed(stages): b=W(a,b)
        return b
    def play(stages,x):
        for a in stages:x=rho(a,x)
        return x

    # Whole-machine head reduction of a literal term on a suffix.
    # When a=b in a saturated U, memoize the exact reduct of U a a z
    # on EMPTY suffix. Reuse only with the same three node identities,
    # by lifting that grouped path over the untouched suffix. No detected
    # state pattern is assumed to be a loop. Off for single resets.
    dynamic_peak = [0]
    def run(y,args=(),memo=False):
        cache={}
        # The persistent DAG holds only the terms passed into runs.
        # Extra nodes created inside individual runs are dense pairs
        # in a temporary arena. The only returned values inspected are
        # heads, counts, and equality to prescribed input subtrees.
        base=len(nodes)
        arena=array('I')
        def instantiate(c,x):
            nxt=base+len(arena)//2
            if nxt-base+len(w)>CAP_DYNAMIC:
                raise Unknown(('temporary node cap',nxt-base))
            for s in w:
                if s=='L':arena.append(c);arena.append(x)
                else:arena.append(x);arena.append(c)
                x=nxt
                nxt+=1
            return x
        executed=expanded=ucount=hits=0
        def reduce(p,stack,can_cache):
            nonlocal executed,expanded,ucount,hits
            while True:
                while p>=LEAVES:
                    if p<base:p,x=nodes[p]
                    else:
                        i=(p-base)*2
                        p,x=arena[i],arena[i+1]
                    stack.append(x)
                if len(stack)>CAP_STACK:raise Unknown(('stack cap',len(stack)))
                if p==K and len(stack)>=2:
                    p=stack.pop();stack.pop()
                    executed+=1;expanded+=1
                elif p==U and len(stack)>=3:
                    a=stack.pop(); b=stack.pop(); z=stack.pop()
                    if can_cache and a==b:
                        key=(a,z)
                        val=cache.get(key)
                        if val is not None:
                            p,tail,ne,nu=val
                            expanded+=ne;ucount+=nu;hits+=1
                        else:
                            before=expanded;ubefore=ucount
                            executed+=1;expanded+=1;ucount+=1
                            p,tail=reduce(b,[a]*r+[instantiate(a,z)],False)
                            cache[key]=(p,tail,expanded-before,ucount-ubefore)
                        stack.extend(tail)
                    else:
                        executed+=1;expanded+=1;ucount+=1
                        p=b
                        stack.extend([a]*r)
                        stack.append(instantiate(a,z))
                else:return p,stack
                if executed>CAP_EXECUTED or expanded>CAP_EXPANDED:
                    raise Unknown(('contraction cap',executed,expanded,ucount,hits))
        p,st=reduce(y,list(reversed(args)),memo)
        counts=(executed,expanded,ucount,hits)
        dynamic_peak[0]=max(dynamic_peak[0],len(arena)//2)
        st.reverse()
        return p,st,counts

    # Determine the prefix cost only by execution on a fresh inert name.
    z,tail,_ = run(rho(U,X,u))
    assert z==X
    t=len(tail)

    def width(alpha):
        q=0
        for a in alpha:
            q=r if a=='A' else 2*r-2+lam+(J+1)*q+D
        return q
    def delta(alpha):
        assert alpha and alpha[0]=='A'
        return (alpha.count('A')-1)*(r-2)+alpha.count('B')*(2 if r==2 else r-1)
    def selector(alpha,end):
        assert alpha[0]=='A'
        p=end
        for i,a in enumerate(alpha[1:],1):
            if a=='A':p=pad(r,app(U,f(p)))
            elif r>=3:p=pad(width(alpha[:i+1])-1,app(U,f(p)))
            else:p=pad(J*width(alpha[:i])+D+lam,p)
        return p
    def selU(alpha):return selector(alpha,pad(r-1,U))
    def phase(e):return [U,app(U,f(selector(v,pad(r-1+e,K))))]
    gain=P+delta(v)+t-2
    for e in (0,1):
        args=[Y] if k else []
        h,tail,_=run(play(phase(e),X),args+[Z])
        assert h==X and len(tail)==len(args)+1+gain-e and tail[-1]==Z

    correction_counts={}
    @lru_cache(None)
    def corr(n):
        if not n:return []
        c=d-1
        small=(n+c*gain)%d
        b=(n+c*gain-small)//d
        seq=[K]*b+phase(1)*small+phase(0)*(c-small)
        assert d*b==n+c*gain-small
        # Check the actual stage action on n arguments with a 2-slot
        # suffix. The suffix marks survival and order of its entries.
        h,tail,cost=run(play(seq,X),[Y]*n+[Z,U])
        assert (h,tail)==(X,[Z,U]),('corr',n,h,len(tail))
        correction_counts[n]=(len(seq),cost[0])
        return seq

    def appwidth(b):
        assert b>0
        per=r+1+r*len(corr(P-1))
        last=r*len(corr(1))-1 if k else 0
        return P+2*r+b*per+last
    def build(items):
        p=W(app(U,K),app(U,K))
        for item in reversed(items):
            p=chain(corr(P-1),W(app(U,item),p))
        if k:p=chain(corr(1),p)
        z,tail,cost=run(p,[X])
        assert z==X and len(tail)==appwidth(len(items))
        assert tail[:len(items)]==items,('prefix',len(items))
        return p,cost[0]

    def key(y):
        j=0
        while y>=LEAVES and nodes[y][0]==K:
            j+=1; y=nodes[y][1]
        assert y==U or y>=LEAVES and nodes[y][0]==U
        return j,y==U
    prefixes=[f(selU(v[:i])) for i in range(1,len(v)+1)]
    c0=max(key(p)[0] for p in prefixes)
    a0=c0+2*r+10
    vv=v+v
    if k:
        case='I'
        alpha=v[:-1]
    else:
        h1=vv[:-1]
        if r>=3:case='IIa'
        elif h1[-1]=='B':
            case='IIb'
            a0+=width(h1)
        else:case='III'
        m=h1[:-1] if case=='III' else h1
        q=width(m)
        alpha=m[:m.rindex('A')]
    h=appwidth(a0+5)
    hg=appwidth(a0+2)
    N=k*(J*h+D)+r*(k+1) if k else J*h+D+q+r
    W0=J*N+D
    H=W0+N+r
    ell=H-r*(k+2)+2 if k else H-q-2*r+2
    assert H-ell>=3
    slots={}
    def setslot(j,n,p):
        assert 1<=j<=a0+5
        data=pad(n,p)
        assert j not in slots or slots[j]==data
        slots[j]=data
    setslot(1,a0,K)
    setslot(2,H+r-4,U)
    setslot(a0+3,H-a0-6,U)
    for p in prefixes:
        c,bare=key(p)
        j=c+(2 if bare else 1)
        assert j>=(4 if k else 5)
        setslot(j,H+r-j-2,U)
    i=a0-r+2
    if case=='III':
        setslot(i,W0-i+2,K)
        setslot(4,N-5,U)
    else:setslot(i,H-i-3,U)
    if case=='IIb':
        j=a0-q+2
        setslot(j,W0-j-1+q,K)
    entries=[slots.get(j,K) for j in range(1,a0+6)]
    L,Lcost=build(entries)
    if alpha:
        exitHead=app(U,f(selector(alpha,pad(r-1,K))))
        exitCount=H-ell+r+delta(alpha)-2+t
    else:
        exitHead=K
        exitCount=H-ell-1+t
    exitSlot=pad(hg-a0-2+ell-2,exitHead)
    g,gcost=build([K]*a0+[exitSlot,K])
    print('layout',case,'t',t,'prefix',a0+5,a0+2,'h,hg',h,hg,'N,H',N,H,'build-cost',Lcost,gcost,flush=True)
    def Put(p):return corr(P-1)+[app(U,p)]
    if k:
        body=[U]+corr((J-k)*r+D)+[app(U,L)]
    else:
        j={'IIa':width(vv),'IIb':J*q+D,'III':P}[case]
        body=[U]+corr(t)+[U]+Put(pad(j-1,app(U,L)))
        if case=='III':body+=Put(K)
    finish=corr(t)+[U]
    receiver=app(U,f(selU(v)))
    print('correction n:(stages,executed)',correction_counts,flush=True)
    # Local checks use the full stage transform on an inert marker,
    # including startup. No appender, selector or marker is rewritten
    # by a hand-supplied equation inside run.
    if full!='chain':
        F=play(body,X)
        z,tail,FC=run(F,[Y])
        assert z==Y and len(tail)==N and tail[:len(entries)]==entries, ('F',z,len(tail))
        G=W(F,F)
        controls=sorted(set([K,U,app(U,Z)]+body+finish+prefixes))
        resets=[]
        for ctrl in controls:
            z,tail,cost=run(G,[ctrl])
            assert z==U and tail==[F,F],('reset',ctrl,z,len(tail))
            resets.append(cost[0])
        z,tail,exitcost=run(G,[g,Z])
        assert z==X and len(tail)==exitCount+1 and tail[-1]==Z,('exit',z,len(tail))
        # Check the real final receiver and its immediately preceding stage.
        # All r copies of the last U and r copies for each correction count.
        stack=[p for p in reversed(finish) for _ in range(r)]
        z,tail,receivecost=run(receiver,[play(finish,F)]+stack+[g,Z],memo=True)
        assert z==X and len(tail)==exitCount+1 and tail[-1]==Z,('receiver',z,len(tail))
        if w=='LLDL' and r==3:
            # Validate the exact lifted cache costs against an uncached
            # execution on the same repeated state and suffix.
            reference=[K,K,K,K,g,Z]
            hd,rest,uncached=run(G,reference,memo=False)
            hd2,rest2,cached=run(G,reference,memo=True)
            assert hd==hd2==X and len(rest)==len(rest2)==exitCount+1
            assert rest[-1]==rest2[-1]==Z and uncached[1:3]==cached[1:3] and cached[3]>0
            print('uncached/cached',uncached,cached,flush=True)
        print('F cost',FC[0],'resets',len(resets),sum(resets),'exit',exitCount,exitcost[0],
              'receive+exit',receivecost,'nodes',len(nodes),flush=True)

    if full:
        output=J*hg+D
        a=(output+(D+r)//J+r+exitCount+d-1)//d
        n=a*d+1-r-exitCount
        assert n>=0 and J*(n-output)>D+r
        stages=[g]+[K]*a+body+finish
        term=chain(stages,receiver)
        # Verify syntactic closedness of the constructed application DAG.
        seen=set()
        pending=[term]
        while pending:
            p=pending.pop()
            if p in seen:continue
            seen.add(p)
            if p>=LEAVES:pending.extend(nodes[p])
            else:assert p in (K,U)
        print('full plan','a',a,'n',n,'out',output,'nodes',len(seen),flush=True)
        z,tail,cost=run(term,[X]+[Y]*n,memo=True)
        assert z==X and len(tail)==output,('full',z,len(tail),output)
        print('full PASS',n,output,'executed,expanded,U,hits',cost,'nodes',len(nodes),flush=True)
    print('max temporary nodes',dynamic_peak[0],flush=True)
    corr.cache_clear()
    app.cache_clear()

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    if not sys.argv[1:]:
        raise SystemExit("Pass WORD:r:full, WORD:r:local or WORD:r:chain for each case")
    print('caps persistent nodes,temporary nodes,stack,executed,expanded',CAP_NODES,CAP_DYNAMIC,CAP_STACK,CAP_EXECUTED,CAP_EXPANDED)
    for arg in sys.argv[1:]:
        w,r,flag=arg.split(':')
        assert flag in ('full','chain','local')
        try:check(w,int(r),flag if flag!='local' else False)
        except Unknown as exc: print('UNKNOWN',arg,exc,flush=True)
