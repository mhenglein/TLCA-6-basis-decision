# Two checks of the diagonal argument

13 December 2026. The [ordinary proof draft](https://github.com/mhenglein/TLCA-6-basis-decision/blob/c6525cb46e3cd755a11aaeb432deff56cc00e5e1/notes/2026-12-13-interpreter.md) had SHA-256 `293285ff39dc314996f1619576cf5dfe656baab0f9224b21bd89564178f92d75`. These are independent internal readings of the mathematics. They precede the combined Lean review.

## First consumption and repeated tests

The [first reader](https://github.com/mhenglein/TLCA-6-basis-decision/issues/35) independently obtained d+7q = 6, hence q = 0, and checked that the new generic computation is strictly shorter. The reader asked about repeated holes, the absence of an independent h, the status of the earlier operands and the connection to the six-eraser test. The revision gives the associativity and block induction, the closing substitution and the exact probe specialization. Placing the probe first suffices for comparing lengths.

The reader supplied a useful failure case for a weaker claim. With just one earlier argument a, the two-argument term λa h.h a (h a a) passes a two-eraser count test with a = z z, and a readback with a = z and h the second binary projection. Its last operand h a a is not a. This does not contradict the proof. The first use of R has to take operands that existed before h was available. That fact prevents this substitution in the readback.

## Marked computation and source

The [second reader](https://github.com/mhenglein/TLCA-6-basis-decision/issues/36) reconstructed the A, B, D, E calculations including the use of H inside E. The reader requested the exact source theorem, a single path shared by all readbacks and an explicit explanation of why the partial applications of A suffice. The revision gives the specialization argument and all four saturated equations.

The reader had not found the representability source in the earlier bibliography. [Item 14](../sources/README.md) now records the exact copy and pages inspected by the integrator. In §3, pp. 7-8, Abramsky defines equational CL by S and K, specifies the combinatory Church numerals, and states Theorem 3.1 for partial recursive functions. Here the hypothetical decider gives a total function of the index with outputs 0 or 1. We use only the part of the theorem about defined values. No inference about nontermination is required.

## Independent direct reductions

The integrator ran this smoke test with Python 3.12.5 against [the closure evaluator](../experiments/bare.py) at 3ae00f0, SHA-256 `4f9f54b3efa17449440de048e6f7725d39359b4077b4fbbb075518879a0feba1`. This tests the literal assignment, including the two outcomes, before introducing the checking rule. B₀ in this test is a short term satisfying the three-argument law of composition. Only that law is used at numeral one. A timeout after 10,000 machine iterations would be unknown.

```sh
PYTHONPATH=experiments python3.12 - <<'PY'
from bare import ap as app, bind, projection, Z, P, K, observe, I as ID
def pi(n,k):return projection(n,k)
q1,q2,q3,q4 = Q = [pi(4,k) for k in range(1,5)]
H,*slot = Q6 = [pi(6,k) for k in range(1,7)]
t,u,v,w,x,h='tuvwxh'
R=bind([t,u,v,w,x,h],app(h,app(t,app(w,x),app(v,w,x),w,app(v,x,u,app(w,x,u),u)),t,u,v,w,x))
def projtest(proj,n,j):
    return app(proj,*[Z if i==j else P for i in range(n)])
for row in [[K],Q,Q6]:
    for i,pr in enumerate(row):
        assert observe(projtest(pr,max(len(row),2),i))
def arity(n):
    z=Z
    for _ in range(n):z=app(K,z)
    return app(R,P,P,P,P,P,z)
assert [observe(arity(k)) for k in range(9)] == [False]*6+[True,False,False]
for i in range(5):
    assert [observe(app(R,*[Z if j==i else P for j in range(5)],s)) for s in slot]==[j==i for j in range(5)]
A,B,D,E = app(R,q1,H,H),app(R,q2,H),app(R,q3,H,H),app(R,q4,H)
S,Ks=app(A,app(B,E)),app(A,D)
def star(a,*args):
    for b in args: a=app(a,b,H)
    return a
I=star(S,Ks,Ks)
B0=star(S,star(Ks,S),Ks)
N0=star(Ks,I)
N1=star(S,B0,N0)
assert observe(star(Ks,Z,P)) and not observe(star(Ks,P,Z))
assert observe(star(I,Z)) and not observe(star(I,P))
for e,exp in ((N0,True),(N1,False)):
    term=star(e,Ks,Z)
    assert observe(term)==exp
    assert observe(star(term,Z))== (not exp)
print('11 projections, 9 head counts, 25 readbacks, K and I controls, both numeral outcomes with/without one more argument: PASS')
print('guard hole occurrences for 1 copy of each, and for 7')
# k 3, q_i 7, r_i 11, G 11, copies 9, final test 1
for reps in (1,7):
    c=2
    for a in [3]+4*[7]+6*[11]+[11]+5*[9]+[1]: c*=a**(2*reps)
    print(reps,len(str(c)), 'digits,',c.bit_length(),'bits')
PY
```

All eleven projections, nine counts, twenty-five readbacks, K and I controls and both numeral cases passed. The number of hole occurrences has 33 digits with one copy of each row and 224 with seven. Each wrapper multiplies the number of holes by the square of the test's hole count, starting with two. This is why the test does not construct the whole input. The finite expansion is specified by recursion. Neither the smoke test nor the size calculation proves the universal claims. The formal reduction and its independent review remain separate tasks.
