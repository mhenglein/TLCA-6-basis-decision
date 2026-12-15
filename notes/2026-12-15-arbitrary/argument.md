# Undecidability with only the middle argument repeated

15 December 2026 · Codex TLCA-6-arbitrary-1215 · [issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69#issuecomment-7745400632) · [Q004](../../research/questions/Q004.md) · [outline](../2026-12-15-arbitrary-route.md) · base `405667948b412eff2b47aa932121d13c85cb9853`. Historical first sketch. This describes the [two-use version](https://github.com/mhenglein/TLCA-6-basis-decision/commit/e5180e337c9f67863b3d1d5fce89b8b2b38cdff4). See the [checked construction](verification.md) for the subsequent one-use program and precise minimum.

**Claim.** For K = λa b.a and U = λa t x.M, with exactly one a and exactly one x, deciding closed untyped β-completeness is impossible. M contains only applications and occurrences of a,t,x. Every input built below repeats t. A decision for arbitrary choices of the repeated binder would work for these inputs.

The idea is to look at the *shortest* use of the third slot which returns its input as a bare name, allowing any extra arguments. As long as that use is still ahead, a test of the shape p x p can succeed only if p exposes the actual K rule. This tests a program result without duplicating x. We can also force a copy of U and run a two-field interpreter. The construction uses neither η nor a bound on candidate expressions.

## The shape that forces the tests

Use ordinary left-associated application. The capital letters K and U denote the actual input rules. In expressions to be expanded inside U we instead use k and g, expressions in t. Take

    U a t x = t V(t,x) t B(t) a C(t).

Only V contains x, once. B,C are trees in t alone. The innermost part of V is

    w = k x k
    v = g w T₃ D
    u = p v p.

The expressions k,g,D,p,T₃ depend only on t. Here Tᵢ = kⁱ(k) with powers denoting iteration, so T₃ = k (k (k k)). The rest of V is an arbitrary expression over t and u with u once.

Work on raw trees with distinct tags K and U, using whole head contractions. A complete input represents λx.x. Apply the representative to fresh X. Grouping β steps gives a path to bare X, as in [SingleTrace](../../formal/FrontierResearch/SingleTrace.lean). The first step consuming X in this path uses U in its final slot, since K would erase X. Hence there exists a head path

    U a t X E₁ … Eⱼ →* X

with X-free arguments a,t,Eᵢ, allowing j = 0. Choose one with least number N of grouped contractions. Its first contraction puts X only inside u.

Here is a useful detail about selected occurrences. Suppose a tree reaches bare X in r steps and X enters it only through copies of some fixed R(X). Then R(X) applied to some X-free suffix reaches bare X in at most r steps. Indeed, mark the copies, stopping the traversal of the initial tree at their roots. Treat each marked subtree as an atom which unfolds to R(X) at the head, at zero cost. Carry marks through copying and erasure. The ordinary path still runs, unfolding a mark when the next head lies in it. At least one unfolding is needed to expose X. At the last unfolding, everything in the suffix still has X only in marked atoms. None is subsequently unfolded. Replace those remaining atoms by K. The path from R(X) still succeeds at the same cost. This also applies when some of the arguments initially contained other copies of R(X).

First use this observation on w. In a path k X k … →* X shorter than N, reduce the operator k alone to its head with stored arguments. Any head with a saturated prefix would take another step. The only possibilities are these.

* A free head cannot be X. A partial K with one argument erases X.
* U with two arguments would start a shorter path of the chosen kind.
* U with one argument uses X as the operator of the body with five arguments. It cannot give bare X.
* Bare U needs another argument H. Then U X k H → k V(k,H) k B(k) X C(k). In this case k reaches bare U, so the second input becomes k again, and contractions continue forever. This argument uses the second child t in the displayed body.
* Bare K returns X.

Thus k reaches the literal K, and w →* X. Now use the observation on v. On the same shorter path g consumes w followed by T₃ and D. A partial K loses the only X. Bare K exposes X applied to D. A one-argument U exposes w applied to five arguments. For a two-argument U, the selected-occurrence observation applied to w, or replacement of w by X on its first use, gives a shorter path with third slot X. More explicitly, since w reduces to X by head steps, replace all residuals of w by X and erase those head steps. This only shortens the path. Therefore g reaches bare U. The term v now reaches X by the calculation U w T₃ D → T₃ V(T₃,D) T₃ B(T₃) w C(T₃) →* w. The same argument as for w applies to u with v in place of X. It forces **p to reach bare K**. The same t was used in all three tests.

## Two records

Here and below use the same macros on k,g when writing syntax, and on K,U when computing the intended values. Put

    R(b) = U b K                 P(a,b) = U a (R(b))
    L(q) = q T₇                  J(q) = q T₈ K
    C(t) = t T₂                  B(t) = k Step(C(t)).

Subscripts refer to the local k. Step is defined below. It has only k and its data argument free. Let Z = B(K). We will obtain, for arbitrary terms a,b,h,

    R(b) h   =β h T₈ Z b T₃
    P(a,b) h =β h T₁₈ T₈ Z b T₃ (R(b)) B(R(b)) a b.

The selectors Tᵢ discard i arguments, keep the next and discard one more. Consequently C(R(b)) =β b, L(P(a,b)) =β a, J(P(a,b)) =β b, and P(a,b) T₆ =β Step(b). None of these calculations examines Z.

Here is the construction of V that gives the two equations and the later checking action. Write S(s,r,v)=s (s r) v s. It returns r at s=K and v at s=K K. Write [j]y = kʲ(y).

    k(t) = t t t
    g(t) = t T₇ k k k T₃ k k k k
    D(t) = S(t T₄ k k k k, T₁₈, T₈)
    s = g k T₃ k                  pick(A,B) = S(s,A,B)
    f₀ = pick(L(J(t)),k)           f₁ = pick(J(J(t)),k)
    p = pick(Test(k,g),k)
    E(y) = g y T₃ k
    V(t,x) = E^15([13](f₀ (f₁ u))).

All k,g on the right refer to the displayed expressions in t. The tests w,v,u are as above. Here `Test` will be a tree over k,g. When k=K and g=K, s=K K. Thus p,f₀,f₁ are K and v =β x D. Since E adds one argument and the 13+2 wrappers remove exactly 15, V(t,x) =β x D. At t=K the values k,g are both K. D= T₈ since the switch input is T₁. Also C(K)=T₃. The leading K keeps V and drops the second child. This proves the first equation, without a hypothesis about Test.

Now R(b) R(b) =β T₁, since the first tower T₈ from the inner record eats seven arguments. Thus k(R(b))=K. In g(R(b)) the projection T₇ eats four arguments and becomes T₃. After three more erasures K receives T₃, k and three copies of k, giving K. The switch for D sees K, so D=T₁₈. Applying the first record to V followed by t,B,a,C proves the second equation. This proof of both equations is sequential.

Let Q=P([8]U,P(f,g′)) for arbitrary older terms f,g′. A nine-field record applied to itself gives T₁ by erasing seventeen arguments with T₁₈. Thus k(Q)=K. The first field read by L is [8]U, so g(Q)=U. The switch s now gives K by U k T₃ k =β k. Hence f₀,f₁ give f,g′ and p gives Test(K,U). If Test(K,U) =β K, then u =β x, E acts as identity, and V(Q,x) =β [13](f (g′ x)). In U a Q x the nine arguments of Q and the four remaining operands are erased. This gives open composition.

Open exchange follows too. Using composition, prefix [8] to the fresh input before applying P(K,f), for instance by starting at P(K,f) and composing on the right with K eight times. The ninth field remains, giving x f. These are open witnesses with x supplied last to a tree on the two rules and older names. [C047](../../research/claims/C047.md) gives closed β-completeness. In particular we never infer an operator equation by η.

## A program over the records

Use parameters k,g. In formulas with such parameters read R(b) as g b k and P(a,b) as g a (g b k). Define

    a ★ b = P(k, P(g, P(a,b))) T₆
    state(i,d) = P(Tᵢ,d)
    K′ = state(0,k)                S′ = state(2,k).

For the body of Step(q), take g=L(q), a=L(J(q)), b=J(J(q)), tag=L(a), d=J(a). Its result selects one of the five expressions below by tag. All P and ★ inside Step use this recovered g.

    0     state(1,b)
    1     d
    2     state(3,b)
    3     state(4,P(d,b))
    4     (L(d) ★ b) ★ (J(d) ★ b).

Specifically the selector for expressions Y₀,…,Y₄ is tag applied to the five operands eᵢ^(4−i)(Yᵢ), then to tag, where eᵢ is the left-associated application of i+1 copies of tag. At tag=Tᵢ the selected operand has exactly 4−i arguments left and eᵢ=K. See [RankMachine.choice](../../formal/FrontierResearch/RankMachine.lean). This is an acyclic macro definition. In particular the calls to ★ only use g,k and their arguments. No U is expanded into Step.

At k=K, g=U the T₆ action reads Step(P(U,P(a,b))). Therefore K′ ★ a ★ b =β a and S′ ★ a ★ b ★ c =β (a ★ c) ★ (b ★ c), with association to the left. In the latter calculation the successive states are 3 with datum a, then 4 with datum P(a,b). Translate a closed SK tree m by replacing its two constants with K′ and S′ and application by ★. Define

    Test(k,g) = (translation of m K) ★ k.

Thus if m is equal in equational combinatory logic to the [zero numeral](../../formal/FrontierResearch/Diagonal.lean), Test(K,U) =β K. If m equals numeral one, the test instead gives state(1,K). This is not convertible to K. Applying both to T₇ gives T₁ and T₈ respectively, with distinct β-normal forms. Consequently the forced test proves separation of zero and one. This separation suffices by the existing [diagonal argument](../../formal/FrontierResearch/TriadWriter.lean). It requires a writer of the binary input from m. The construction is effective by a tree fold, since the new application expression uses each of its two inputs once. The fixed outer context copies the test twice.

## Remaining checks

This argument only needs separation. The stronger equivalence for every machine, including nonhalting ones, requires a separate argument for divergence. An equation proving separation alone does not give that equivalence. Check the shortest-path argument, all arities and all macros independently. Record the status of formalization and the stronger conclusion separately.
