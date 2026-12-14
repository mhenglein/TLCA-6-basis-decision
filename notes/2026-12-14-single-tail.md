# A single projection for every remaining last-repeat shape

14 December 2026 · [Issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69) · [Main Lean statements](../formal/FrontierResearch/SingleCriterion.lean) · [Earlier exclusions](2026-12-14-single.md)

Let K and U be the only primitives. Write U t b x for a ternary rule in which t,b occur once each, with no bound on x. Use [closed untyped β-conversion](../research/problem.md). The following characterization reduces the outstanding cases to a single type of question about a raw head computation.

1. The body must have the shape A P₁ … Pₘ (B Q₁ … Qₙ x) R₁ … Rᵣ. Here (A,B) is (t,b) or (b,t). Each P,Q,R is a nonempty application tree on x alone. Empty lists are allowed. The displayed final x in the inner child is separate from the n blocks.
2. When r = 0, the pair is a basis exactly when m > 0.
3. When r > 0, exclude A = t with m = 0. In every other case the pair is a basis **if and only if** there is a closed K,U tree D with

       D f {x}ʳ⁺¹ →* f.

Braces denote separate operand slots. The free names f,x are distinct, all inert slots may use the same x, and f at the end must be bare. Each step contracts a whole saturated K or U at the head, preserving all surplus operands. The criterion is uniform in the shapes and counts of the blocks. Existence of a tree or a finite trace can still be **open**. There is no search bound in this theorem.

In particular the last input to be settled at three copies, V t b x = b (t x) (x x), is a basis exactly when some D satisfies D f x x →* f. The other 279 inputs are settled by [C041](../research/claims/C041.md) and [C042](../research/claims/C042.md). The same kind of trace tests the [earlier power family](2026-12-14-single-project.md), there with ⌊R/J⌋+1 inert slots.

## The closed convention

Write [d]a for d nested applications of K to a. For **any** ternary rule and every d ≥ 0, including zero, [SingleProbe.exact_test](../formal/FrontierResearch/SingleProbe.lean) proves that some closed representative of λf.[d]f exists if and only if a closed raw K,U tree D satisfies D f {x}ᵈ →* f. Expanding K gives a pure closed target. In one direction, apply the representative to the indicated free names. The grouped head exposure argument of [SingleTrace](../formal/FrontierResearch/SingleTrace.lean) gives the path.

Conversely, interpret the raw tree in the lambda calculus with an arbitrary term for f, and a possibly different term at **each** x leaf. Each head step can be performed on this interpretation. In particular, when a raw argument is copied the same interpretation of that argument can be used in all copies. The relation Matches permits the separate choices needed before such a step. The raw computation never needs to contract a free head.

To justify closing the binders, suppose p a {x}ᵏ reaches bare f. Then p itself must reach a partial primitive. Otherwise it is either stuck at a free head, which would keep at least one operand, or still takes a step. In the latter case determinism forces this step in the given path, so induction on its length applies. A partial primitive actually converts to a lambda.

Now if p {x}ᵈ reaches f, any matching interpretation t of p converts to [d]s, where s interprets f. Induct on d. For zero use the interpretation of the path. For d positive the preceding observation gives t =β λz.M. Weaken t,s under this binder and take the next x to mean the freshly bound variable z. Induction on p x with one fewer inert input gives M =β [d−1]s under the binder. Therefore t =β [d]s by congruence and the action of K. Apply the same reasoning to the first binder of D f to obtain the closed target. Every step closing a binder uses a lambda already exposed by the operator.

## Composition

Only sufficiency for the surviving r > 0 shapes needs a new construction. Assume a closed projection of depth r+1. Write Eᵢ for a tree with Eᵢ z =β [i]z on arbitrary inputs. The assumption supplies Eᵣ₊₁ and K supplies E₁.

Supply [m]b to the outer slot A and [n]a to the inner slot B of U, respecting binder order. This defines a tree W(a,b) with

    W(a,b) x =β b (a x) R₁[x] … Rᵣ[x].

For a block L, L[z] replaces all its leaves by z. In the following equations R[z] stands for the entire list of r operands. From here on, calculations use β-conversion, including reductions inside operands. Since W(Eᵣ₊₁,Eᵢ) gives Eᵢ₊₁, we have all positive depths. Hence

    H(f,g) = W(g,W(f,E₂ᵣ))
    H(f,g) x =β f (g x).

The two calls produce R[g x] and R[x]. The projection consumes both lists. The expression H has one occurrence of each of its two slots and exposes a lambda. By iterating composition with K we obtain Into(a,j) x =β a ([j]x) for j ≥ 0, starting at a. See [SingleTail](../formal/FrontierResearch/SingleTail.lean) and [SingleRoute](../formal/FrontierResearch/SingleRoute.lean).

## Exchange when b heads the body

Let h be the number of operands at the head of R₁. Then R₁[[h]a] reduces to a. Put e = E₄ᵣ₋₂ and define

    T       = Into(U,n)
    C(a)    = Into(U ([n]a),m)
    L(a)    = W(T,H(C([h+1]a),C(K ([m]e)))).

Here T x gives U ([n]x), and C(a) y gives W(a,y). Thus L(a) x is β-convertible to

    W([h+1]a, W(K ([m]e), T x)) R[x].

Write w for the first element of R[x]. By β-conversion the next call gives W(K ([m]e), T x) ([h]a) followed by R[w] and the remaining r−1 operands of R[x]. The inner call gives

    (T x) ([m]e) R[[h]a]

with those same 2r−1 further operands. The first member of R[[h]a] reduces to a, and (T x) ([m]e) gives W(x,e). So we have W(x,e) a followed by 3r−2 operands. The final call gives e (x a) followed by r more operands and the previous 3r−2. This returns x a. See [SingleSecond](../formal/FrontierResearch/SingleSecond.lean).

For V itself this simplifies to H(f,g) = V g (V f D) and L(a) = V V (H(V (D a), V (K D))) where D has depth two. In this formula D a plays the role of [2]a.

## Exchange when t heads the body

Here m ≥ 1. The expression H(Eᵣ,y) has y in its rightmost slot up to n K wrappers. Hence

    T = Into(U ([m]W(Eᵣ,E₂ᵣ)),n)
    T y =β H(Eᵣ,y).

Put J(a) = U ([m−1]T) ([n+1]a). On x this gives T Pₘ[x] a R[x]. Thus Eᵣ discards R[x] and returns Pₘ[x] a. If h counts the operands at the head of Pₘ, the tree L(a) = Into(J(a),h) gives L(a) x =β x a. See [SingleFirst](../formal/FrontierResearch/SingleFirst.lean). The proof for t needs the nonempty prefix.

## Completing both constructions

Now I = H(L(K),K) gives identity and hence E₀. The term Z = W(K,K Eᵣ₋₁) satisfies Z x =β R₁[x]. Use identity, exchange and composition to abstract one occurrence of y in H(Eᵣ₋₁,H(f y,g)). This gives b with b y z =β [r−1](f y (g z)). Therefore

    W(Z,b) x =β f R₁[x] (g R₁[x]).

The r−1 remaining operands are exactly the ones erased. For h the number of arguments at the head of R₁, compose W(Z,b) with Eₕ. The common retraction recovers x on both branches. The final composition exposes a lambda, so [SingleCopy](../formal/FrontierResearch/SingleCopy.lean) can close under the binder and use RankOpen.enough for all closed terms. This also covers terms without a normal form.

## Checks and limits

Run `python3.12 -B notes/2026-12-14-single-tail.py`. The [checker](2026-12-14-single-tail.py) uses the literal input body and an extra primitive P at depth r+1. It contracts explicit trees for identity, exchange, composition and the S action for all 333 shapes satisfying the conditions of step 3 through six copies of x, including shapes for which the earlier weight test excludes the pair. See the [counts](../results/single-tail.txt). This is a check of the conditional construction only. The theorem and the closed interpretation are in Lean.

The [arity estimate](2026-12-14-single-arity.md) excludes this projection trace for V. Some [larger cases](2026-12-14-single-cascade.md) admit it. Inert-input tests on isolated intermediate terms can miss activations. For instance V f on inert inputs reaches the first supplied name as soon as two are supplied, whereas (V f) (V f) x reaches f x (f (x x)) ((x x) (x x)). This reaches an applied f, so this example alone does not decide the question.
