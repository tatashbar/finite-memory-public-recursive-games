"""Exact rational checks for the finite public-controller theorem.
Only Python standard library; these finite checks do not replace the general proofs.
"""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict

count = defaultdict(int)
def check(group, clause):
    if not clause:
        raise AssertionError(group)
    count[group] += 1

N,G,FORCE = range(3)
acts = (N,G,FORCE)
alltuples = list(product(acts,repeat=2))
def live(a):
    return FORCE not in a and a != (G,G)

# Fully observed prefix: the executed tuple is the next letter.
for H in (1,2):
    lev = [[()]]
    for k in range(H):
        lev.append([h+(a,) for h in lev[-1] for a in alltuples if live(a)])
    internal = [h for k in range(H) for h in lev[k]]
    leaves = lev[H]
    alltests = [dict(zip(internal, x)) for x in product(acts,repeat=len(internal))]
    def prefixlaw(d0=None,d1=None):
        law = {():F(1)}
        for k in range(H):
            result = {}
            for h in lev[k]:
                weight = law[h]
                for a in alltuples:
                    if not live(a):
                        continue
                    w0 = F(int(a[0] == d0[h])) if d0 is not None else F(int(a[0]!=FORCE),2)
                    w1 = F(int(a[1] == d1[h])) if d1 is not None else F(int(a[1]!=FORCE),2)
                    result[h+(a,)] = weight*w0*w1
            law = result
        return law
    mu0 = prefixlaw()
    check("prefix",sum(mu0.values())==F(3,4)**H)
    left = [prefixlaw(d0=d) for d in alltests]
    right = [prefixlaw(d1=d) for d in alltests]
    for j,u in enumerate(left):
        for k,v in enumerate(right):
            m = prefixlaw(alltests[j],alltests[k])
            for h in leaves:
                check("prefix",u[h]*v[h]==mu0[h]*m[h])
    # Sets of live histories of length H. Exhaustively verify deterministic labels
    # against every adaptive pure prefix strategy of the example.
    worst_report = []
    for A in [leaves, [( (N,N), ) * H]]:
        mass = sum(mu0[h] for h in A)
        opt = F(1)
        for bits in product((0,1),repeat=len(A)):
            err0 = max(sum(u[h] for bit,h in zip(bits,A) if bit!=0) for u in left)
            err1 = max(sum(v[h] for bit,h in zip(bits,A) if bit!=1) for v in right)
            opt = min(opt,max(err0,err1))
        check("classifier",opt*opt<=mass)
        if len(A)==1:
            check("classifier",opt==F(1,2)**H)
        worst_report.append(opt)
    # When the executed tuple is hidden, both deviation laws have total 1
    # on the SAME live state word; the pointwise affinity factorization fails.
    both_N = dict.fromkeys(internal,N)
    u,v = prefixlaw(d0=both_N),prefixlaw(d1=both_N)
    both = prefixlaw(both_N,both_N)
    check("hidden",sum(u.values())==sum(v.values())==sum(both.values())==1)
    check("hidden",sum(u.values())*sum(v.values()) != sum(mu0.values())*sum(both.values()))
    print(f"H={H}: exact chosen classifier errors (all live, all-N word) {worst_report[0]}, {worst_report[1]}")

# Small exact rational chain evaluator with the Never outcome.
# Rows are (probability, live successor or None, terminal mark or None,
# payoff tuple or None). A live row has no artificial settlement payment.
def chain(rows, marks, never_payoff=(F(0),F(0))):
    states = list(rows)
    W = set(states)
    while True:
        Wn = {s for s in W if all(t in W for p,t,tag,g in rows[s] if p)}
        if Wn==W:
            break
        W = Wn
    out = {s:tuple(never_payoff)+tuple(F(z=="Never") for z in marks) for s in W}
    O = [s for s in states if s not in W]
    d = len(O)
    A = []
    for s in O:
        livep = defaultdict(F)
        rhs = [F(0) for _ in range(2+len(marks))]
        for p,t,z,g in rows[s]:
            if not p:
                continue
            if t is None:
                y = tuple(g)+tuple(F(z==w) for w in marks)
            elif t in W:
                y = out[t]
            else:
                livep[t] += p
                continue
            for j,val in enumerate(y):
                rhs[j] += p*val
        A.append([F(t==s)-livep[t] for t in O]+rhs)
    for j in range(d):
        k = next(k for k in range(j,d) if A[k][j])
        A[j],A[k]=A[k],A[j]
        v=A[j][j]
        A[j]=[a/v for a in A[j]]
        for k in range(d):
            if k!=j and A[k][j]:
                q=A[k][j]
                A[k]=[a-q*b for a,b in zip(A[k],A[j])]
    for s,rowv in zip(O,A):
        out[s]=tuple(rowv[d:])
    for s in states:
        check("chain",sum(out[s][2:])==1)
    return out

def exact_br(mdp, marks, i, never_payoff=(F(0),F(0))):
    states=list(mdp)
    # Exact enumeration on the small finite MDP; at least one deterministic
    # stationary tester simultaneously attains the supremum.
    vectors=[]
    for choice in product(*(tuple(mdp[s]) for s in states)):
        sol=chain({s:mdp[s][a] for s,a in zip(states,choice)},marks,never_payoff)
        vectors.append(tuple(sol[s][i] for s in states))
    best=tuple(max(v[j] for v in vectors) for j in range(len(states)))
    check("BR certificate",best in vectors)
    V=dict(zip(states,best))
    W=set(states)
    while True:
        Wn={s for s in W if any(all(t in W for p,t,z,g in row if p) for row in mdp[s].values())}
        if Wn==W:
            break
        W=Wn
    for s in W:
        check("BR certificate",V[s]>=never_payoff[i])
    for s in states:
        scores=[sum(p*(g[i] if t is None else V[t]) for p,t,z,g in row) for row in mdp[s].values()]
        check("BR certificate",all(V[s]>=v for v in scores) and max(scores)==V[s])
    return V

marks=("GG","Force","Never")
def build(H,style,tester=None):
    def shock(a):
        return (None,"Force" if FORCE in a else "GG",(F(-1),F(-1)))
    states=list(range(H))+(
        ["ref"] if style=="ref" else ["force"] if style=="force" else ["safe","punish0","punish1"])
    def row(s,chosen=None):
        # Probabilities of each player's action at this mode.
        prs = ((F(1,2),F(1,2),F(0)),)*2
        if s=="force":
            prs=((0,0,1),)*2
        elif s=="safe":
            prs=((1,0,0),)*2
        elif s=="punish0":
            prs=((1,0,0),(0,0,1))
        elif s=="punish1":
            prs=((0,0,1),(1,0,0))
        entries=[]
        for a in alltuples:
            p=F(1)
            for j in range(2):
                p*=F(int(a[j]==chosen)) if j==tester else F(prs[j][a[j]])
            if not p:
                continue
            if not live(a):
                entries.append((p,*shock(a)))
                continue
            if isinstance(s,int):
                t=s+1 if s+1<H else style
            elif s=="safe" and a!=(N,N):
                t="punish0" if a[0]!=N else "punish1"
            else:
                t=s
            entries.append((p,t,None,None))
        check("native rows",sum(e[0] for e in entries)==1)
        return entries
    return {s:row(s) for s in states} if tester is None else {s:{a:row(s,a) for a in acts} for s in states}

r=chain(build(0,"ref"),marks)["ref"]
check("signed",r==(F(-1),F(-1),F(1),F(0),F(0)))
for H in (1,2,3,4):
    p=F(3,4)**H
    a=chain(build(H,"force"),marks)[0]
    b=chain(build(H,"safe"),marks)[0]
    check("signed",a==(F(-1),F(-1),1-p,p,F(0)))
    check("signed",b==(-(1-p),-(1-p),1-p,F(0),p))
    check("signed",sum(abs(x-y) for x,y in zip(r[2:],a[2:]))/2==p)
    check("signed",sum(abs(x-y) for x,y in zip(r[2:],b[2:]))/2==p)
for i in (0,1):
    check("signed",exact_br(build(0,"ref",i),marks,i)["ref"]==0)
    check("signed",exact_br(build(2,"force",i),marks,i)[0]==-1)
    safe=build(2,"safe",i)
    check("signed",safe["safe"][G]==[(F(1),"punish"+str(i),None,None)])
    check("signed",safe["safe"][FORCE]==[(F(1),None,"Force",(F(-1),F(-1)))])
    v=exact_br(safe,marks,i)
    check("signed",v[0]==v["safe"]==0 and v["punish"+str(i)]==-1)
print("N/G/F H=2: live-prefix mass 9/16; reference / Force / safe max BR 0 / -1 / 0; after hidden-action coarsening both deviation live-word masses 1")

# Support check: a small positive settlement probability is not rounded to zero.
for p in (F(1,3),F(1,17),F(1,1009),F(0)):
    rows={"s":[(p,None,"yes",(F(1),F(1))),(1-p,"s",None,None)]}
    out=chain(rows,("yes","Never"))["s"]
    check("support",out==((F(1),F(1),F(1),F(0)) if p else (F(0),F(0),F(0),F(1))))
print("Same positive support: terminal mass 1 even at 1/1009; Never mass 1 at probability zero")
# Stationary product punishment with positive Never probability (L/R example).
# At L the tester chooses the smaller equal-label match probability.
for denominator in (2,4,12):
    for a in range(denominator+1):
        for b in range(denominator+1):
            p,q=F(a,denominator),F(b,denominator)
            z=min(p*q,(1-p)*(1-q))
            check("product security",z<=F(1,4))
            check("product security",z+(1-z)*F(1,5)<=F(2,5))
z=F(1,4)
low=[(z,None,"Terminate",(F(-1),F(0))),
     ((1-z)/2,"L",None,None),((1-z)/2,"R",None,None)]
dead=[(F(1),"R",None,None)]
mark2=("Terminate","Never")
mc=chain({"L":low,"R":dead},mark2)
check("product security",mc["L"]==(F(-2,5),F(0),F(2,5),F(3,5)))
check("product security",exact_br({"L":{0:low,1:low},"R":{0:dead,1:dead}},mark2,0)["L"]==F(-2,5))
print("Fair independent L/R product: terminal probability 2/5, Never 3/5, tester cap -2/5")
print("PASS",sum(count.values()),"exact assertions")
print("Groups:",", ".join(f"{k}={count[k]}" for k in sorted(count)))
