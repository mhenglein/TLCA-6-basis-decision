# Why two arguments per rule cannot suffice

13 December 2026. [Issue 61](https://github.com/mhenglein/TLCA-6-basis-decision/issues/61). This is a transfer of a known lower bound. See [Legrand, A basis result in combinatory logic](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/basis-result-in-combinatory-logic/306DF60857C5A842C9793FBBAA4A2970), JSL 53 (1988), 1224–1226. The publisher extract gives the theorem about primitive rules and the test X A B C → C A B. The following argument works in the repository's closed β convention.

## A partial binary rule stores only one value

Use raw applicative trees with leaves A,B or tagged proper rules of arity one and two. Tags avoid any ambiguity of decomposing an interpreted lambda term. Evaluate just the head, treating whole rule applications as individual contractions. A variable head with any argument list is terminal. A rule with too few arguments is terminal and can store at most one argument. The usual leftmost weak head path in lambda terms follows these very groups when the interpreted term converts to a bare name. A short group would end in a leading lambda. Each successful group consumes at least one beta contraction, so this gives a finite rule computation by induction on the head path length.

Say a tree exposes a name at cost m if it reaches that variable head in m rule contractions, or it reaches a binary rule storing one argument and the stored argument recursively exposes that name at the remaining cost. Charge zero for entering a stored argument. This is an inductive relation requiring a finite derivation. A bare operator has no exposed name. Determinism of the tagged head steps and the unique stored argument imply that at most one name is exposed, by induction on a derivation against any other derivation.

The [paper](../output/pdf/ternary.pdf) calls this relation “records” to distinguish it from evaluation. If D = λp q.q then D a records a by the storage clause even though it reduces to the identity. The only bridge we need is [a path to a bare name implies a record](../formal/FrontierResearch/BinaryBridge.lean#L103). The converse is false. At D a b the stored case no longer applies. Its record is b by a whole contraction and comes from the right child.

## Application lemma

If p q exposes a name at cost at most m, then p or q exposes it at cost at most m. Induct on m, with the consequence that an arbitrary application tree on designated leaves exposing the name has some leaf exposing it at no greater cost, by structural induction.

While p takes a head step, replay it under the final q. The cost drops by one, so apply induction to the new application and prepend the step on p if necessary. A variable head gives its own name. A bare binary operator stores q and so gives the exposure of q. A unary operator with q, or a binary operator already storing u, contracts once. Its result is an application tree built from q, or from u and q. The smaller cost bound and the structural consequence give exposure by a supplied argument. If this is u, then p exposes the same name at no extra cost. These cases also handle m = 0, when any contraction is excluded.

## Contradiction

A complete input represents λa b c.c a b by a closed tree X. Take the raw Z = X A B. Enlarge the available syntax for this argument only by both binary projections. Applying Z to the first forces exposure of A. Applying it to the second forces B. Neither bare projection can expose a name. By the application lemma Z itself exposes both, impossible. The argument uses the same raw Z in the two tests, independent of the outside projections.
