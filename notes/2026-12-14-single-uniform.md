# One linear target for K and a ternary rule

Let U t b x = M be **any** ternary applicative rule. A binder can be absent or have arbitrarily many occurrences. Use [closed untyped β-conversion](../research/problem.md), including divergent targets. The following are equivalent.

1. K and U form a basis.
2. They represent the single closed linear term λa b y x.a x (b y).
3. There is a finite application tree P[a,b] with leaves from K,U,a,b such that P[a,b] y x =β a x (b y) on four distinct free names.
4. There are two such trees L[f,g], H[f,g] with L[f,g] x =β x f and H[f,g] x =β f (g x).

Each tree can have arbitrary occurrences of its older names. A newer input is supplied **after** the tree. Giving a tree permission to use x internally would defeat the test. See [SingleUniform](../formal/FrontierResearch/SingleUniform.lean).

Completeness implies representability, and applying the representative to a and b gives P. For (3) ⇒ (4) take

    I      = P[K,K] K
    L[f,g] = P[I,K f] K
    H[f,g] = P[P[K f,g],K] K.

Substitution into (3) gives I x = x and the two required actions. The converse (4) ⇒ (1) needs more care.

## Separating the surviving leaves

In each open tree replace every older name occurrence by its own fresh name, recording a renaming back to f,g. This leaves actual K,U atoms intact. An application of a renaming cannot create a head redex. Thus the path exposing the outer free head lifts to a path before renaming, with a specified source name, the same number of operands and corresponding operands convertible after renaming. Formally use [Head.trace](../formal/FrontierResearch/Head.lean) with a substitution by variables, then confluence and cancellation at a free head.

Repeat on the operands. In the composition result we find one source i for f, one j for g and the unique new input x for x. In particular i ≠ j. Before renaming we get i (j x). Similarly we recover x i for exchange. Replace all unused older names by K. The resulting L(f) and H(f,g) have **one syntactic occurrence** of each displayed parameter. Substituting arbitrary terms gives the same actions. See [SingleFresh](../formal/FrontierResearch/SingleFresh.lean), [SingleOrigin](../formal/FrontierResearch/SingleOrigin.lean), [SingleSelect](../formal/FrontierResearch/SingleSelect.lean) and [SingleOpen](../formal/FrontierResearch/SingleOpen.lean).

Moreover the separated composition tree exposes a lambda **before** accepting x. Otherwise its application could only end at a free head with the untouched x as last operand, whereas the only operand here converts to j x. This uses head exposure and separation of distinct free heads. Substitute any older terms for i,j to retain that exposed lambda. This is where the proof obtains an actual binder.

## Linear abstraction

From now on work under one fresh binder. A term is old if it comes by weakening an application tree in the previous context. We can implement any one-hole context C[x] of old terms by an old term D satisfying D x = C[x]. For the hole use H(L(K),K), acting as identity. If D implements C, use H(p,D) for p C[x] and H(L(p),D) for C[x] p. Here p is old.

This gives an operator T with T a x = x a from L. We also need an operator B with B a b x = a (b x). The two occurrences in H meet at a fork, with one-hole contexts E,F,G. Let E′,F′,G′ implement them. For H(a,b) of the form E[F[a] G[b]], the context H(E′,H(F[a],G′)) takes b to H(a,b). For E[F[b] G[a]], use H(E′,H(L(G[a]),F′)). In either case a occurs once, so abstract it. See [SingleWire](../formal/FrontierResearch/SingleWire.lean) and [SingleJoint](../formal/FrontierResearch/SingleJoint.lean). Only the displayed actions are used.

## Recovering a duplicate

Assume one slot of M occurs at least twice. Let N be the number of leaves of M. Form an operator C acting as a Church pair by abstracting z from

    C z = B (T (T z)) (B B T),       C z y r = r z y.

Use markers W₀ = I and Wⱼ₊₁ = B (B Wⱼ) C, so Wⱼ₊₁ z w = Wⱼ (C z w). For each j there is an old decoder Dⱼ with Dⱼ (Wⱼ z) = z. Take D₀ = I, then abstract p from Dⱼ (p K) K to form Dⱼ₊₁. See [SingleMarker](../formal/FrontierResearch/SingleMarker.lean).

Put W_N z at the repeated slot of U and W_N K at the other two. For a subtree A of M let h be the number of operands on its left spine. Its substituted value is W_{N−h} applied to data defined recursively as follows.

* A leaf has data z or K according to its slot.
* At a fork A₁ A₂ take the pair of the data of A₁ and the **whole substituted value** of A₂.

The marker equation proves this by induction, since the left child has spine length h−1 and every spine has length less than N. See [SinglePayload](../formal/FrontierResearch/SinglePayload.lean).

Decode the root and follow two marked leaves. A single selected branch needs just the left or right projection K or K I and, on the right, the appropriate Dⱼ. At the fork separating the selections use a receiver acting by a b ↦ d₁ a (d₂ b). Here d₁ follows the left path and applies an arbitrary old f, and d₂ decodes the right, follows its path and applies an arbitrary old g. Abstract a from B (d₁ a) d₂ to obtain that receiver. So [SingleRead](../formal/FrontierResearch/SingleRead.lean) gives a decoder yielding f z (g z). Although M duplicates its slot, the **input tree** using the decoder and U contains z only once.

One-hole abstraction now gives an old A with A z = f z (g z). Use H(A,I), which exposes a lambda. Its body converts to f z (g z) by applying it to the new name. Conversion under this lambda and [RankOpen.enough](../formal/FrontierResearch/RankOpen.lean) give all closed targets. There is no η step.

## Why no multiplicity promise is needed

If no slot repeats, M has at most three leaves. In fact all 3 + 9 + 54 bodies of sizes 1 through 3 fail at least one of the actions just used. [SingleUniform.small](../formal/FrontierResearch/SingleUniform.lean) checks the three syntax tests by computation in Lean. The last-only and protected tests block I x = x. The other guard preserves a condition on immediate operands that forbids B f f x = f (f x). These are the [same head-path invariants](2026-12-14-single-four.md) used for the finite classification. Thus (4) forces a repeated slot and the construction always applies.

## Limits and independent checks

* [SingleObserve](../formal/FrontierResearch/SingleObserve.lean) expresses (3) by four ordinary lambda-calculus weak head paths. Expose P[a,b] y x →* a l r, then l →* x, r →* b q and q →* y. This uses head exposure and confluence in the forward direction. Conversely combine the four conversions by congruence.
* [SingleSharp](../formal/FrontierResearch/SingleSharp.lean) also permits just one older name, Q[a] b y x. No three-leaf linear test of the form Q[t] b x = M(t,b,x), each letter once in M, works uniformly. Use U t b x = M(t t,b,x) with Q[t] = U (K t). It passes the test but fails completeness by [C046](../research/claims/C046.md). This includes composition alone. No general lower bound on closed tests is asserted.
* For the [C044](../research/claims/C044.md) family and the allowed [C045](../research/claims/C045.md) shapes, composition alone **does** suffice. Starting with K and iterating H(K,−) gives every positive-depth projection with an exposed lambda. [SingleLimit](../formal/FrontierResearch/SingleLimit.lean) closes those projections and applies the respective criteria.
* [SingleLimit](../formal/FrontierResearch/SingleLimit.lean) also transfers [C033](../research/claims/C033.md) to (2) and the trace predicate. On unrestricted inputs even this fixed linear target has undecidable representability. A positive instance has a finite witness. These tests give no bound on the initial tree or its path lengths. [Q004](../research/questions/Q004.md) remains open.
* Run `python3.12 -B notes/2026-12-14-single-uniform.py` for the [controls](../results/single-uniform.txt). The decoder check **supplies** P with its four-input action and tests all 1,620 ordered choices of two equal leaves across all 405 four-leaf labelled bodies. Unlike the Lean proof, the script also sends f to the right and g to the left. An initial version omitted the reversed receiver, giving g as the exposed head on the reversed pair. The new receiver abstracts a from H(T (d₁ a),d₂) in that case. Six longer spines and all twelve three-leaf examples are checked separately.

[C002](../research/claims/C002.md) and [C003](../research/claims/C003.md) already give ordinary arguments using open exchange, composition and duplication. The fixed-K proof here reduces this to one linear test, includes the small bodies, and formalizes the construction directly. [Broda and Damas (1997), p. 604 n. 1](https://doi.org/10.1017/S0956796897002888) cite Statman (1986), Theorem 1, on extending affine bases to the pure calculus. See the [source inventory](../sources/README.md). The precise earlier theorem was not independently checked here. This note gives a direct construction for the stated open tests and closed convention, with no priority claim and no external mathematical premise.
