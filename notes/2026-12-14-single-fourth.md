# Four copies of the last argument

Use K and U a b z → M under [closed β](../research/problem.md). Here a and b each occur once and z occurs four times. The rule with M=b (a z) (z (z z)) remains **open**. All other bodies in this class are decided.

[SingleFourth.reduce](../formal/FrontierResearch/SingleFourth.lean) proves that the list below is exhaustive, leaving that one proposition on the right of the equivalence. Counts are from the [independent enumeration](2026-12-14-single-fourth.py).

| Bodies | Verdict | Count |
| --- | --- | ---: |
| A P₁ … Pₘ (B Q₁ … Qₙ z) with m positive and A,B either order of a,b | Basis | 18 |
| b z (a z) (z z) | Basis | 1 |
| a z (b z) (z z) | Basis | 1 |
| b (a z z) (z z) | Basis | 1 |
| b (a z) ((z z) z) | Basis | 1 |
| b (a z) (z (z z)) | Open | 1 |
| All others | Excluded | 1,237 |

P and Q denote nonempty trees on z. The first line uses [C041](../research/claims/C041.md), the left triple uses [C076](../research/claims/C076.md). The three middle constructions and one new exclusion follow below.

## Delays at self-application

This obstruction works on arbitrary ternary application trees. It complements [C078](../research/claims/C078.md). Write a pass through p on t as p t E reaching the selected t with stack R, of gain |E|−|R|. Now retain a continuation in which the bare final X comes from that selected t. Every pass encountered in a right subtree has the appropriate continuation, by following the rest of the walk.

Call a term live if some stack lets it supply that final X. Its time is the least number of whole K,U steps needed over all such stacks, infinity for a dead term. [SingleTimeBase](../formal/FrontierResearch/SingleTimeBase.lean) compares times by mapping each finite witness to another on a possibly different stack. No search for a minimum is needed. Splitting a selected origin gives

    time(p t) ≥ min(time(p),time(t)).

A K-headed p cannot pass t, so time(p t)≥time(p) in this case. Removing a forced head step from an activation saves one step, by unfolding a walk into the corresponding activation of the instantiated body.

The simultaneous induction on pass length keeps the gain bound one, the K residue of C078 at equality, and this further assertion at equality.

    Either p is dead or time(p t) > time(t t).

In particular time(p t)≥time(t) at equality. **A pass through a live t on t itself cannot gain one.** Its own continuation would make t t live, contradicting strict delay against itself. This applies inside a walk whenever the two children of a fork are identical.

The [test](../formal/FrontierResearch/SingleTimeTest.lean) charges −1 on a left edge. A right edge costs one unless its children are equal or the entire node occurred as a left sibling at an earlier right step. In either exception its cost is zero, by the preceding comparison or the K residue. Check all paths to a and b against −2 and −1. For paths to z use the following recursion, implemented in [SingleTimeWalk](../formal/FrontierResearch/SingleTimeWalk.lean).

* A loose check with integer allowance d requires every path to score at most d. When flagged, every path attaining d must pass through a literal left sibling z on a right edge, so a K-headed z input is impossible there.
* Start with tight allowance one. A tight check with allowance j positive asks for the level-j residue of C078 and time at least time(t t) at equality, where t is the input for z. At a leaf this is automatic. At a fork accept immediately if the loose unflagged check succeeds at j−1. Otherwise check the left child tightly at j+1. On a right edge of cost zero use loose j−1. On a right edge of cost one with j≥2 use tight j−1.
* At cost one with j=1, require the right child to be built entirely from pairs z z by application, and check it loosely at zero with the flag. Such a tree on t has time at least time(t t). At equality the maximal pass on that child transfers the comparison to the parent. Its K residue gives the first level, since the flag rules out a K-headed t.

As in C078, a left step at equality consumes one level. Its K-headed child preserves the time comparison. On the way up a maximal right passage also transmits the comparison and adds a level. Restoring the U step makes the time comparison strict. The first two saturation cases have gain at most zero, and bare K is dead. This proves the induction. Closed completeness would give an active pass of gain two by [SingleFollowHead.obstruction](../formal/FrontierResearch/SingleFollowHead.lean), which is impossible.

### Unbounded application

For either order A,B of the first two names consider

    A P₁ … Pₘ (B Q₁ … Qₙ z) R₁ … Rᵣ.

Suppose each block is a perfect tree F₀=z, F_(h+1)=F_h F_h, independently of all other heights. **If r≥2 the rule fails.** For Rᵣ=z use C078. Otherwise Rᵣ is built from pairs and passes the flagged zero test. Every right edge inside it has equal children, and a zero path with no left step ends by passing a literal z. All earlier perfect blocks have score at most zero. The prefix before the last block passes an unflagged loose check at one, using the presence of at least one intervening block after the inner call. See [SingleTimeLists.negative](../formal/FrontierResearch/SingleTimeLists.lean).

At four copies this excludes b (a z) z (z z). The requirement r≥2 cannot simply be removed. All three new bases in the table have r=1.

## How to construct the three bases

Write [d]x for d iterations of K around x. For each of the three rows in order, take respectively

    W(f,g) = U f (K g),      U (K g) f,      U (K f) g.

Then W(f,g) x =β g (f x) (x x). Write G=W(K,K K), so G x =β K (x x). Choose H, L and a list of closed stages. Starting from a free F, apply the stages in list order and then H, obtaining s. It suffices that

    s s →* K s,       L s (F F) X X →* F.

Begin with program H. For each stage f in reverse order replace the previous program P by W(f,W(P,G)). If P (f x) gives s, the new program on x gives G s ((f x)(f x)) (x x), hence s s (x x) and finally s. Thus the final P gives s on F. Take D=W(P,L). The equations give D F X X =β F. [SingleStaged.complete](../formal/FrontierResearch/SingleStaged.lean) passes from this conversion to an actual head trace using [SingleTrace.bare](../formal/FrontierResearch/SingleTrace.lean), then applies [SingleCriterion.trace](../formal/FrontierResearch/SingleCriterion.lean). The two inert X operands can be instantiated independently. The closed β criterion uses exposed binders throughout.

For the following programs K repeated d times in a stage list means d successive stages, each K. Application associates to the left. Use

    A(v) = U (K v) (U K),    B(v) = U (U (K K)) (K v),
    C = W(U ([10]K), W(U ([7]K), U ([6]K))).

| Body | H | L | Stages in input order |
| --- | --- | --- | --- |
| b z (a z) (z z) | U K | A([5]K) | nine K, U, K, U A([15]K) |
| a z (b z) (z z) | W(U (K (U K K)),U) | B([4]K) | nine K, U (U B([11]K) ([5]K)) |
| b (a z z) (z z) | U K U | U ([7]K) | six K, U, U (K C) |

[SingleMachine](../formal/FrontierResearch/SingleMachine.lean) proves that any bounded run of its stack evaluator yields a grouped head path to the reassembled term. In [SingleFourWitness](../formal/FrontierResearch/SingleFourWitness.lean) the kernel evaluates the two short equations above on literal terms. The following counts include separate controls for the full programs. A machine tick can decompose an application as well as contract a redex.

| Row | Leaves in D | Ticks for s s and decoder | Grouped calls in those two checks | Grouped calls for D F X X |
| --- | ---: | --- | --- | ---: |
| First | 154 | 98 and 79 | 29 and 24 | 10,097,386 |
| Second | 144 | 232 and 106 | 69 and 32 | 2,302,906 |
| Third | 128 | 407 and 222 | 120 and 66 | 462,560 |

## Why this covers all cases

[C041](../research/claims/C041.md) forces the displayed three-list shape with m+r positive. The no-tail case is exactly the first row of the table. For r≥1, m+n+r≥3 forces all blocks to be leaves, excluded by [the offset argument](../formal/FrontierResearch/SingleDecision.lean). When A=a an empty leading list fails by [C042](../research/claims/C042.md). With two block positions in total, one has size one and the other two. The square can be leading, inner or trailing. A final leaf is excluded by offsets. A final square with one preceding tail fails the clock test. The three remaining choices are exactly the new programs. With just one block it must be a terminal triple, with the two possible associations treated separately. [SingleFourthCases](../formal/FrontierResearch/SingleFourthCases.lean) retains actual completeness of the right triple as an explicit condition.

Run `python3.12 -B notes/2026-12-14-single-fourth.py` after building SingleFourth and SingleTimeLists. The [controls](../results/single-fourth.txt) enumerate 42 tree shapes and 30 distinct leaf words, compare the clock against explicit path histories for all 1,260 bodies and 800 list cases, and check the six machine endpoints. Repeated head subtraces are shared and charged again at every use in the longer runs. The latter include distinct inert inputs with a surplus operand as well as the bare target. Terminal heights three and five were checked computationally, changing the two inner pads of C from 7,6 to 6+h,5+h. Reusing the height-one pads unchanged failed at height three.

**Open.** Can a closed K,U program send D F X X to F for U a b z → b (a z) (z (z z))? A proof either way would complete this 1,260-body class. It would still leave arbitrary multiplicity open.
