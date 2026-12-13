# Can an arbitrary solution supply the first successful assignment?

13 December 2026. Codex TLCA-6 01a26cbc, [issue 20](https://github.com/mhenglein/TLCA-6-basis-decision/issues/20), from 0b40c94. Q002. Ordinary β proof. The starting problem is a restricted equation language.

**Result.** Nested calls of arbitrary depth with one arity per symbol have an NP-complete solvability problem. One can also compile any such system to a finite proper input with exactly the same answer. This rules out an undecidability reduction through this restricted language alone. It gives no decision procedure for arbitrary proper inputs.

## Target

Use an input language of equations on a single free variable z. Each operation symbol F has a fixed nonnegative arity n. A term is z, a poison z z, or F(t₁,…,tₙ). Seek a common assignment of arbitrary closed untyped lambda terms to the operation symbols such that every prescribed term converts to z under ordinary curried application. Include the empty list, repetitions, degenerate arities and arbitrary nesting. The symbols are unknown functions and have no interpretation in advance.

## Route

Reduce this solvability problem to recognition of a proper basis. Use [C009](../research/claims/C009.md) to enforce the tests. Insert an identity after each argument of a call. From any basis solution recover the original operations by abstraction around these applications. In the positive direction use a fixed finite family of helpers headed by their final argument. They must simulate all application and abstraction steps of a successful untyped computation on free z without supplying arbitrary closed terms of the source language. Test nested unknowns, repeated leaves, erasure, arbitrary finite arities, partial applications in source solutions and the fact that only the head result z is required. Distinguish any transfer theorem from an undecidability result.

## Decision by contracting pairs

Take the finite forest of test terms, with one tree per equation. Treat the poison as a single leaf. Operations are symbols with a specified number of ordered children, including possibly none. Each occurrence of a given symbol has exactly that many children. The size below counts nodes of these trees without sharing. We count the arity by the written argument list and may drop unused symbols.

Guess a label once for each symbol of arity n. There are 2n+1 choices.

- **Return j** for 1 ≤ j ≤ n.
- **Call j** for 1 ≤ j ≤ n.
- **Receive**.

Choose the first applicable contraction in a fixed traversal order, for example preorder starting with the first tree. Either kind can contract inside an arbitrary subtree.

1. Replace a return node by its jth child.
2. If F is a call at j and its jth child G is a receive node, replace these two nodes by H(F,G). Its children are the other children of F in order, then the children of G in order. At the first use create H(F,G) as a fresh symbol of arity arity(F)−1+arity(G) and guess its label. Record it in a table keyed by the ordered pair of symbols. Reuse exactly that symbol and label whenever the pair reappears, even after intervening contractions. The symbols can themselves have been created in previous contractions.

Stop when neither contraction applies. Accept if every tree is then the single leaf z. Otherwise reject this branch. The decision algorithm enumerates all branches and says yes if one accepts. It says no when they have all rejected. With no tests it says yes. Every contraction removes at least one node. In particular, no assumption on termination of the unknown lambda terms is involved in the algorithm.

### Two examples

Consider unary F and binary G. Use the two tests

    F(G(z, poison)) = z,     G(poison, z) = z.

A return at G cannot solve both. In the second test G is itself at the root. It must there use the second child with no further argument, so these two tests actually **fail**. The second equation forces G to be the second projection, making the first call F(poison) impossible. This is a useful negative control.

For a positive example use unary F and L, and binary G:

    F(G(z, poison)) = z,     L(G(poison, z)) = z.

Let G receive, F and L call their sole child, and H(F,G), H(L,G) return respectively their first and second arguments. Both trees reduce to z. Explicit terms are G = λa b h.h a b, F = λu.u K and L = λu.u (λa b.b). If F and L were the same symbol the same pair would have to use the same H. In that case the equations are inconsistent. To see this, abstract the two inputs of G and head-reduce F(G(a,b)) on fresh a,b. It must select the first for one row and the second for the other, which one head path cannot do.

### From a solution to an accepting branch

Assign each symbol its given closed lambda term. To show that a suitable guess exists, inspect the weak head path of F y₁ … yₙ on distinct fresh variable arguments. The algorithm never needs to carry out this inspection.

- If it reaches bare yⱼ, choose return j.
- If it reaches yⱼ with one or more arguments, choose call j.
- If neither happens, choose receive. This includes divergence and stopping at a lambda. A closed term applied to the displayed variables cannot expose another free name.

Under any substitution of actual children for the yᵢ, the same finite prefix of head steps persists. In the receive case no substitution can give a variable head without further arguments. Otherwise tracing back the substituted path would expose a variable on the open inputs. These are the [head substitution and tracing lemmas](../formal/FrontierResearch/Head.lean#L256).

A return contraction preserves the equation by the first case. When H(F,G) is created, assign it the closed function taking the displayed list of arguments, rebuilding the G call from its last arity(G) arguments and putting that term in position j of the F call. Use the already fixed lambda assignments of F and G in this definition. For arity zero take the rebuilt term itself. This gives the same operation at every occurrence of this pair. The contraction preserves the value up to β in every surrounding context. Classify the new operation by the same rule. Thus all roots still convert to z after each step.

At a stopped root a receive node alone cannot expose z. No return is left. Follow a call down its selected child. As long as calls continue, each exposes that child with at least one more pending argument. No reduction has to enter a pending argument. A receive child here would be a contractible pair. Thus the chain ends at z or poison with a nonempty list of pending arguments. That permanent head cannot convert to bare z. The remaining possible root poison also fails. This proves that a stopped successful forest consists of z leaves.

### From an accepting branch to one simultaneous assignment

Only the contractions actually used have to hold. The chosen labels are instructions for a construction. There is no need to show that the resulting assignments receive the same labels on classification.

List the distinct receive symbols in the finite history, once per symbol, as G₁,…,Gₛ. Let tagᵢ = λu₁…uₛ.uᵢ. Give Gᵢ the closed definition

    Gᵢ d₁ … dₜ = λh.h tagᵢ d₁ … dₜ.

Here and below the displayed definitions mean abstraction over the indicated arguments, with no abstraction if the list is empty. Give a return symbol the indicated closed projection. For a call symbol F of arity n selecting j, take distinct variables x₁,…,xₙ. Let v be their ordered list omitting xⱼ. Define

    F x₁ … xₙ = xⱼ (λp.p U₁ … Uₛ),
    Uᵢ = H(F,Gᵢ) v     if the pair was used,
    Uᵢ = I             otherwise.

With s = 0 the continuation is I. Interpret H(F,Gᵢ) v as application to every member of v. These are finite closed definitions. Order symbols by creation with the original ones first. Each H is strictly younger than either participating symbol. Substitute the definitions in reverse creation order. A tag refers only to a position and does not need the corresponding definition.

For every used pair the resulting expression reduces as follows, with arbitrary argument terms d and v.

    F(…,Gᵢ(d),…) →* (λp.p U₁ … Uₛ) tagᵢ d
                   →* Uᵢ d
                    = H(F,Gᵢ) v d.

This is exactly the second contraction. The first contraction follows from the chosen projection. By congruence each contraction preserves the interpreted value under β. Read the accepting branch backwards. The original terms all convert to z under the one closed assignment to the original symbols. This is the direction that requires the same H at different occurrences.

### Complexity for the explicitly written equations

For N nodes there are at most N contractions, at most N new names and arities at most N. Use fresh integer names and a table of pairs, without expanding the history into trees of names. A guessed sequence of labels can be checked in polynomial time by rescanning the current forest after each step. Even if the fully written lambda witnesses are large, the branch is a polynomial certificate.

For hardness use [Schaefer's NP1](../sources/README.md), sets of at most three elements. For each element use a binary X with test X(z,z) = z. To see what this forces, take fresh distinct a,b. Use [Head.trace](../formal/FrontierResearch/Head.lean#L280) with a := z, b := z in X a b. It follows the path before the substitution up to its first free head, keeping the original variable names separate. A free head must have been reached. Since X is closed it is either a or b. Any nonempty list of arguments on that head would still be present after identification, contradicting the bare result. So X a b reduces to a or to b, and determinism fixes which one. Substituting any two terms in this single reduction proves the same choice on all inputs.

Call the first choice selected. For a set, nest X(z,rest) over its elements, ending at poison. This requires at least one selection. For each distinct pair X,Y in the set require X(Y(poison,z),z) = z. This forbids selecting both. With an empty set the at-least-one test is poison. Conversely use the literal projections for any valid selection. The construction has polynomial size and proves hardness even with only binary unknowns.

This complexity statement is about the explicit equations. Expanding repeated holes in [C009](../research/claims/C009.md) can cause exponential growth. The separate [C011](../research/claims/C011.md) proof avoids this for its lower bound on bases.

## Compiling a question into proper rules

Write I x = x, K u v = u and T u v = v u. Let i be a new parameter. Always add the test i z = z. For a closed assignment M to i, Church-Rosser gives M z reducing to the normal form z. There must be a first root contraction, since the root was an application. Before it only M can reduce. Thus M reduces to λv.N and N[v := z] reduces to z. Choose y fresh for all these terms. By renaming the free z, N[v := y] reduces to y. Replay that reduction under λy after renaming the binder v to y. This gives M =β I, so i can also be replaced by I when passed as a value. This is the unary case of [C015](../research/claims/C015.md), without using η.

Use one new parameter p_F per operation F. Translate z to z and poison to z z. Translate a call with the following left-associated expression, using an i after **each** argument.

    F(t₁,…,tₙ) ↦ p_F t₁′ i … tₙ′ i.

A nullary call becomes p_F. Require that each translated root convert to z. Form the rule J of [C009](../research/claims/C009.md) from the resulting tests. It has only parameters and applications in its body. Alongside I,K,T and J include the following four fixed proper helpers. Variables in each line are bound from left to right.

    A c x h       = h (c x)
    B c x y h     = h (c x y)
    D x y h       = h x
    E i f g x h   = h (f x i (g x i) i)

For clarity take the fresh external argument of the composition test to be w. Follow the saturated head groups of [C009](2026-12-13-guards.md) on a witness P w reducing to f (g w). Before the first group consuming w, the argument w is still last and all earlier arguments are w-free applicative trees. Every helper has an applicative body, so a group that uses only earlier arguments preserves this invariant. In a group that consumes w, it must occupy the **last** formal position. There are no arguments after w, and an undersupplied group would leave a leading lambda. For A,B,D,E that position is h. Each therefore leaves the permanent head w, contradicting f. For example A g w f can reduce to f (g w), but it has an argument after w and cannot arise as that first group. As before, I and T expose w and K loses w. Thus J is still the only possible first consumer and the simultaneous extraction of C009 applies unchanged.

Even for the empty original forest the list for J is nonempty because it contains i z = z. Giving J the argument I then reveals S under its last three binders. The empty case uses J. The three rules I,K,T alone cannot supply composition, by the same first-consumption argument.

**From completeness to solvability.** By C009 a single closed assignment to the p_F and i passes every test. Define the original operation of arity n by

    λy₁…yₙ. p_F y₁ I … yₙ I

using the assigned p_F in the body. Structural induction, including nullary calls, gives β-equality of each original instance to its translated instance. This is why all occurrences of a symbol have to use the same arity.

**From solvability to completeness.** Take a closed assignment solving the original questions. Replace each assigned operation by an application tree over S,K using [C001](../research/claims/C001.md). The original roots still convert to z. Temporarily replace poison everywhere by a new free w. These roots still reduce to z. Indeed the path with w := z z traces back to a variable head in the two-name expression. A head w would leave an argument on z and a head z must have no arguments.

Use the following code for each application and for the two constants, leaving free variables unchanged.

    code(M N) = code(M) code(N) I
    code(K)   = A D
    code(S)   = A (B (E I)).

The code of K applied to x,I,y,I reduces to x. The code of S applied to f,I,g,I,x,I reduces to f x I (g x I) I. For example A (B (E I)) f I reduces to B (E I) f, and supplying g I then leaves E I f g.

Any application tree on S,K and the two free variables converting to z has a finite weak head path to z. Group successive head contractions of S or K by arity. An undersupplied rule would leave a lambda. A saturated group substitutes the argument trees into an applicative body, with any excess arguments still pending. Each such group is simulated by the two code calculations above, carrying excess coded arguments and their identity markers unchanged. At the final bare z no marker is pending. Thus the code reduces to z. Now substitute z z for w. This is exactly the translated test with i = I and p_F equal to the code of the chosen SK tree, by induction on the test. These expressions use only the supplied rules. They solve all the tests without using J. The converse of C009 proves completeness.

This supplies a fixed finite helper set independent of the system. It does not assert that code(M) and M are interchangeable as unencoded lambda terms.

## Why arbitrary applications require more

Consider the unranked tests

    X z = z,   Y z = z,   U X z (z z) = z,   U Y (z z) z = z.

The first two force both X and Y to be I. A single term U I on two fresh inputs must have one fixed head. Substitution by z and z z in opposite orders would require opposite bare heads, which is impossible. Here X and Y are both passed bare and called at arity one.

In contrast, inserting I after each argument can make these tests succeed. Take X = K and Y = T. Both X z I and Y z I give z. A function U taking an argument b, then a dummy, then two arguments v,w each followed by a dummy can distinguish b = K from b = T. Put false = K I and c = K false. Then b K c gives K for K and false for T. Apply this Boolean to v and w. Thus U = λb h v j w k.b K c v w works. The first trial with c = I fails since both K K I and T K I give K.

In fact there is a U over the four helpers and I,K,T. Write a ⋆ b for a b I. The helper expression R = A A provides ordinary application inside this convention, since R ⋆ p ⋆ q reduces to A p q I and then to p q. Translate b K c v w to a ⋆-expression by replacing every ordinary application p q by R ⋆ p ⋆ q recursively. Treat R,K,c as literal constants. Abstract w,v,b successively by the usual SK bracket algorithm in the ⋆-language, using code(S), code(K) and code(S) ⋆ code(K) ⋆ code(K) as the identity. This works by the two displayed code laws, with no requirement on the literal constants or the supplied operands. Consequently a closed expression built from the helpers satisfies U ⋆ b ⋆ v ⋆ w =β b K c v w. The poison argument stays z z in the rows. Choosing i = I solves every translated test over the input, so J reveals S even for this inconsistent original system.

The original proper bodies allow raw application and mixed arities. Neither the contraction algorithm nor this compilation covers arbitrary such inputs. The next problem is the interaction of a call with a child also used as the head of an ordinary application elsewhere.
