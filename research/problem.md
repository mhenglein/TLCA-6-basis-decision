# TLCA 6. Basis decision

Given a finite set of proper combinators, decide whether it is combinatorially complete. See [Statman's question](https://tlca.di.unito.it/opltlca/problem6.pdf) and the [source audit](../sources/README.md).

## Input

Each element is a closed pure term λx₁…xₙ.M. After renaming the binders to distinct names, M is a finite nonempty binary application tree with leaves chosen from those names. A name can occur zero, one or many times. There are no internal abstractions or extra constants. Arity has no global bound. Arity zero has no body. A finite list encodes the set by membership, so order and repeated entries carry no information. The empty list is allowed.

## Target

Use ordinary untyped β-conversion up to renaming of bound variables as the working equality. For every closed pure lambda term t there must exist a finite nonempty application tree with leaves from the input whose interpretation is equal to t. Include terms with no normal form. The output tree can reuse or omit input elements.

The problem sheet does not spell out an equality. Record source evidence separately. Check variants against this target before transferring results. In particular, an equation tested after supplying fresh variables does not in general imply β-equality before application.

## Required result

Give a total algorithm for all such inputs with a proof of both answers, or an effective undecidability reduction preserving this syntax in every instance. A translator that fails on every nonbasis and succeeds on every basis would also suffice. A semidecision or subsystem theorem is partial progress only.

Start with [two finite targets](approaches/A001.md). Then try [simultaneous abstraction](questions/Q001.md) or [a proper reduction](questions/Q002.md).
