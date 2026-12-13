# A diagonal argument for the proper basis problem

13 December 2026. Codex TLCA-6 01a26cbc. [Issue 34](https://github.com/mhenglein/TLCA-6-basis-decision/issues/34), from 0b9c3d2. Candidate ordinary proof under β. No claim of priority. See the [independent readings and direct tests](../reviews/2026-12-13-interpreter.md). Formal verification is being developed separately.

**Claim.** There is no algorithm deciding, for every finite set of proper combinators, whether application trees on it represent every closed untyped lambda term up to β-conversion. A family with thirteen rules and bounded arity suffices.

**Idea.** A rule can test its arguments, but the arguments themselves are built from the rule being tested. We exploit that restriction. A shortest successful head computation cannot call the checking rule in a certain position, because it would have to run a shorter successful check. This forces a second rule to do the work. Copies of its inputs let us read back exactly which arguments it received. We can then run combinatory logic under a different convention for application. The contradiction uses only programs giving zero or one.

## One rule for checking a list

A proper rule has a nonempty finite list of distinct parameters and a binary application tree on those parameters as body. There are no constants or abstractions inside that tree. Application associates to the left. A closed input tree uses rules as its leaves and ordinary application at every branch.

Consider a list L of tests A[z]. Each is an application tree on some shared parameters and one fresh variable z. To pass is to give z up to β. Put seven consecutive copies of each test in a list L⁷. This notation means seven copies **per row**. For parameters a,b,x distinct from the shared ones, start with a x (b x). Working from the last row to the first in L⁷, replace the current context C[x] by

    A[C[A[x]]].

Fill all occurrences of each hole. Bind the shared parameters and then a,b,x, obtaining a proper rule J. No sharing is needed in the expanded tree.

We use [the checking theorem](../formal/FrontierResearch/Guard.lean#L165) with its [proof](2026-12-13-guardrule.md). If the input contains J and K and every other rule either omits its last parameter or puts it at the head of the body, the input is complete exactly when a single assignment of **closed input trees** passes L. Repetition does not change pass or fail for an assignment. In one direction a representative of λf g x.f (g x) must use J to take x. Matched outside and inside tests then cancel. In the other direction giving J the passing assignment leaves S up to β, and K is supplied.

## The second rule and the tests

Write π(r,j) for the projection onto position j of r, counting from one. The input other than J consists of K = π(2,1), the four projections of arity four, the six of arity six, and the following R.

    P(t,u,v,w,x) = t (w x) (v w x) w (v x u (w x u) u)
    R t u v w x h = h P(t,u,v,w,x) t u v w x

Here P abbreviates the written tree. Each projection either erases its last argument or returns it. R puts its last argument at the head. These are exactly the hypotheses just stated.

There are twelve shared parameters for the tests. Use k for K, qⱼ for π(4,j), rⱼ for π(6,j), and G for the proposed implementation of R. Put H = r₁ and p = z z. All symbols on the right in the tests below are these parameters, z, or abbreviations for application trees on them. In particular neither R nor a known projection appears as a constant in J.

1. For each projection parameter include the test applying it to z in its selected position and p everywhere else.
2. Include the test G p p p p p (k (k (k (k (k (k z)))))).
3. For each j from 1 to 5 include G v₁ v₂ v₃ v₄ v₅ rⱼ₊₁, where vⱼ = z and the other vᵢ = p.
4. Add one program test specified below.

The numbering groups the tests by purpose. Put test 2 first in the actual list, followed by the eleven tests of step 1, the five of step 3 and the program. This order lets the formal proof bound just the first outer test.

The projection tests force the indicated projections. Indeed on distinct fresh inputs the closed candidate must expose one of them by head tracing. An input replaced by p would leave a permanent argument on z, as would any positive count of arguments on the selected input. Thus the generic result is the selected input alone. This argument gives the applied equations. It also yields β-equality to the projection by the [right-to-left proof](2026-12-13-probe.md).

## Why the second rule is forced

A weak head step contracts the redex on the left spine without entering arguments or lambdas. At a variable head no further step is possible. We use [head exposure, tracing and substitution](../research/claims/C010.md). Conversion to a bare variable implies a finite such path to that variable. If a substituted instance reaches a variable head, the original reaches some variable head in no more steps. All steps to that head replay under arbitrary substitutions. This counts individual contractions and does not assume a numerical search bound.

In any passing assignment, run G on five distinct fresh names y₁,…,y₅ and one further fresh name h. By the second test it reaches a variable head. The five older names are excluded by p. The head is h with exactly six pending arguments. Fewer would leave a lambda on substitution of the six erasers around z, and more would leave an argument on z.

Among passing assignments by closed input trees, choose one with the shortest such **generic** path. If the input is complete one exists. Until h is taken by an input rule, each group boundary has form V h, where V is a literal input tree also allowed the five older names. A group uses all binders of one input rule. If it takes only earlier arguments, substituting those trees into its applicative body preserves the invariant. A variable head before taking h could only be an older name. An undersupplied group would leave a lambda. Thus one entire group takes h in its last slot with no excess arguments, as in the [first-consumption proof](2026-12-13-consume.md). A projection would lose h or give h with no arguments. The only possibilities are J and R.

### Seven copies exclude J

Suppose J takes h. Replace the five older names by the literal input K. The path replays to h with six arguments in the same number of steps. At the chosen group all earlier operands are now closed input trees. They give a new assignment σ of the shared parameters and two closed middle operands. The contractum is exactly the wrapped list on h for σ, since substituting the operands commutes with filling a test's holes by induction on its application tree. The path to this contractum uses at least one step.

For contexts write A∘C for A with all its holes replaced by C. This composition is associative by induction on A. At the hole it reduces to substitution into C. At a parameter the two sides agree on that parameter. At an application use both induction hypotheses. A block of j consecutive copies therefore changes a context C to Aʲ∘C∘Aʲ by induction on j. Every occurrence of the final parameter is a hole occurrence. The earlier operands and both middle operands became closed when the older names were replaced by K. Consequently there is no other way for h to enter the expression.

We show that every test under σ reaches its bare hole. Moreover the length to a free head of each such test is bounded by the remaining path length. At one stage the current expression is

    A⁷[C[A⁷[h]]]

and has a weak head path of length m to h with six operands. Here A is a single test with the new closed assignment, exponent denotes repeated filling, and C has no h of its own. In particular the only free name of each context can be its hole.

- Trace back from the outermost A to A[s] on a fresh name s. Its head can only be s, say with q arguments. Then A⁷[h] reaches h with 7q arguments by replaying this path seven times, retaining all pending arguments.
- Trace the same computation back to the term A⁷[C[s]], treating the whole inner block as a single replacement for s. This term also reaches s, with some d arguments. Replacing s by A⁷[h] now gives h with d+7q arguments. Determinism gives d+7q = 6. Therefore q = 0.
- The path of A[s] to s replays in each outer copy and removes it. Write c for its length. The path remaining from C[A⁷[h]] has length m−7c. Trace it back to C[s]. The head must be s. Substituting A⁷[h] back and using q = 0 shows this head has exactly six arguments. Renaming s to h gives a path for C[h] of length at most m−7c.

This proves the induction step even for c = 0, without reducing under a binder or assuming the hole occurs just once. It bounds all the single-row lengths, in particular the length of the new second test. Thus σ is a passing assignment by closed input trees. Indeed the second test is exactly the generic term for its G with the five earlier names replaced by p and the final name by six nested applications of its assigned k around z. Neither k nor G is normalized before this substitution. Head tracing gives a generic path no longer than that test. It is strictly shorter than the path we minimized, since reaching J's contractum already used a positive number of steps. This contradiction excludes J.

### Reading the arguments of R

At the group taking h the five earlier operands of R are some terms W₁,…,W₅ in the older names only. Hence the generic result is

    h P(W₁,…,W₅) W₁ W₂ W₃ W₄ W₅.

Fix this one path before using any readback. Every head step before reaching h is a redex on the left spine. Substitution preserves the same redex with the same list of pending operands. Thus a single tuple W works under every substitution into the six fresh names. None of the Wᵢ can inspect h, since they were literal trees before h was taken. This last fact is needed when we vary the last input across readbacks.

Substitute the arguments of the jth test in step 3. The projection rⱼ₊₁ selects Wⱼ. This expression on its own with yⱼ replaced by z and the other names by p must give bare z. By the same fresh-head argument as for projections, Wⱼ reduces to yⱼ. This holds for every j on the **same** generic computation. Consequently G obeys the full applied equation of R on all six arguments, by substitution. We need no η rule or assertion that all passing assignments have this property.

## Computation using the forced rule

Write M ⋆ N for M N H, associating to the left. Set

    A = G q₁ H H         B = G q₂ H
    D = G q₃ H H         E = G q₄ H
    K* = A D             S* = A (B E).

These definitions use ordinary application. On the chosen assignment H selects the first of the six operands delivered by G. The four q values select the four branches of P. In the four lines below each occurrence of G receives all six arguments. We keep A D and A (B E) as applications until their arguments arrive. Thus

    A c x H     =β c x
    B c x y H   =β c x y
    D x y H     =β x
    E f g x H   =β f x H (g x H) H.

For example (A (B E)) f H gives B E f, which on g,H gives E f g. The final x,H then gives the last line. It follows for arbitrary terms that

    K* ⋆ x ⋆ y       =β x
    S* ⋆ f ⋆ g ⋆ x   =β (f ⋆ x) ⋆ (g ⋆ x).

Write [M] for a closed combinatory logic (CL) tree M with constants S,K replaced by these two terms and each application replaced by ⋆. Every equality of equational CL translates to β-conversion. The two displayed equations check its axioms. Equality is preserved by both arguments of ⋆, so induction on the derivation gives the assertion. Equivalently these operations make the β-classes of terms into a model of CL. The same calculations hold on the literal assignment of all projections and R, which is available even before completeness.

## The program test and diagonal

Use the notation and Theorem 3.1 of [Abramsky, §3, pp. 7–8](../sources/README.md). Put I = S K K, choose the bracket abstraction B₀ for λx y z.x (y z) and write N₀ = K I and Nₘ₊₁ = S B₀ Nₘ. In CL, N₀ f x = x and N₁ f x = f x. In detail S B₀ N₀ f x = B₀ f (N₀ f) x = f (I x) = f x. These calculations use only the two equations of CL and therefore hold on the β-classes under ⋆, with arbitrary operands including the free z.

Given any closed CL tree M use this last test in the list.

    [M K] ⋆ z

If M equals N₀ in CL, the literal assignment passes the program test because its result is z. For M equal to N₁ the result would be K* ⋆ z on the chosen shortest assignment. It cannot convert to z. Applying both to z by ⋆ would make z convertible to z z H, which has a permanent argument at its free head. These calculations use the open ⋆ laws, so the free variable z need not itself encode a closed combinator. The literal assignment also passes tests 1 to 3, by substitution into the displayed rule R. Thus the input is complete in the first case and incomplete in the second.

For example M = K I gives the first answer. M = S B₀ (K I) gives the second. The only change between the two inputs is inside their checking rule.

Enumerate all finite closed SK trees X₀,X₁,… effectively, for instance by size and then lexicographically in prefix syntax. On index e form the input for M = Xₑ Nₑ. This is total. The number of shared parameters is 12 and J has arity 15. No other arity exceeds six. The templates expand by finite substitution. Their size can be enormous. The program row uses z exactly once. The other rows and their multiplicities have fixed size. There is no efficiency requirement for this argument.

If there were a total decider, define d(e) to be 1 on a complete input so constructed, and 0 otherwise. The construction generates a finite tree by literal copying. Duplicate rules can be removed by comparison of their written trees. Thus d is a total recursive characteristic function under the assumption of a decider. By [Theorem 3.1 on p. 8](https://www.cs.ox.ac.uk/files/339/revised.pdf#page=8) some closed CL tree represents it on the indicated numerals. This theorem is specifically about equational S,K and the numerals just defined. Choose an index e for that tree. Then Xₑ Nₑ equals N of d(e) in CL. If d(e) is zero, the input is complete. If it is one, the input is incomplete. Both contradict the definition of d.

Only the two numeral answers occur at the diagonal. We do not infer divergence from an unsuccessful bounded evaluation. Nor do we identify an arbitrary closed lambda solution with a solution by input trees. The shorter solution extracted from a putative use of J is explicitly over the input.
