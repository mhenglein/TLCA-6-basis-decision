# Where a short leading list obstructs exchange

14 December 2026 · [Issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69) · [Closed β convention](../research/problem.md)

Let U a b x give b {a}ᵐ ρₐ(x) {a}ʳ, where **m is zero or one** and r ≥ 1. Each copy is a separate operand. The word for ρ starts with L. Read from x outwards, with L sending v to a v and D sending v to v a.

Find the last run of at least two D's, and take the suffix strictly after that run. If there is no such run, take the entire word as the suffix. Each of the following conditions rules out a basis with K.

* The suffix starts with LD.
* At m=0,r=1 the selected run exists and has length exactly two.

These tests impose no balance assumptions. In particular LDLL fails at either leading count. The second test rejects LLDDL at (0,1). It does not reject LLDDL at (0,2). LLDL is outside both exclusions.

[SingleShortBlock.exchange](../formal/FrontierResearch/SingleShortBlock.lean) excludes the closed term λx y.y x. For words ending in L or a single D, **denied** also excludes the open composition test with two older parameters. A word ending in DD already fails closed exchange by [C062](../research/claims/C062.md). We do not infer the open failure from that conclusion alone.

## Proof

Use the [validity argument of C064](2026-12-14-single-ending.md#why-a-single-d-obstructs-exchange) with inert names F and X. A hit is exposure of head F with any number of operands by the grouped head steps. Reaching bare F is the more restrictive zero-operand case. A term is late if it hits with some number of extra X's. A term is large if it exposes X with at least two arguments. Atoms, late terms and large terms are valid. For valid p and q accept p q when reaching bare F from q would prevent p from reaching bare X or bare U. These clauses define the least predicate.

The [preservation argument](../formal/FrontierResearch/SingleValid.lean) reduces the task to checking one U step. Assume a,b,z valid and a unable to reach bare F. We first show that the middle R=ρₐ(z) is valid. If a reaches neither X nor U, every letter preserves validity. If a reaches X, the prefix through the last D is large. Every subsequent L gives a valid X-headed term that cannot reach bare F.

Suppose a reaches U. The [short-list argument](../formal/FrontierResearch/SingleShortHold.lean) uses two head facts. For any v, a word on v followed by two extra D's, or the single block a v a, on two further inputs reaches v with at least two operands. The first follows from [SingleHeat](../formal/FrontierResearch/SingleHeat.lean) or [SingleSeed](../formal/FrontierResearch/SingleSeed.lean), since the full rule has a D. The second uses [suffixZero or suffixOne](../formal/FrontierResearch/SingleWordTest.lean) on the trivial action of v on two inputs. If v reaches bare F, either operation produces a late term.

1. A prefix ending in DD restores validity. Before the two D's we have either a valid term or a word on some v reaching bare F. This invariant starts at z. An L on a valid input can open the second alternative at that input, and a D on a valid input is always allowed. A further letter in the second alternative simply extends the word. In the first case apply the ordinary rule twice. In the second use the first head fact.
2. The block LD takes a valid v to a valid term a v a which cannot reach bare F. Use the ordinary rule unless v reaches bare F, in which case use the second head fact. The result reaches the partial application U v a.
3. At (0,1) a prefix ending in exactly two D's has the form a p a a. It reaches a ρ_p(a) p, then the partial U ρ_p(a) p. Hence after step 1 it is valid and cannot reach bare F. An extra trailing operand would saturate that U.

For the first exclusion apply step 2 after the selected run, or directly at z. For the second apply step 3 at the end of the selected run. The rest is made of L and LD blocks. Each preserves validity and inability to reach bare F by partiality. The formal argument proves the needed facts under double negation, with no assumption of decidability of head termination.

It remains to put R after t=b {a}ᵐ and before the first trailing a. If R=a y, use [C064's pairing lemma](../formal/FrontierResearch/SinglePairing.lean). For R=a y a we need the [two-operand version](../formal/FrontierResearch/SingleShortPair.lean). The ordinary application rule suffices unless R reaches bare F and t reaches X or U. At X, t R a is large. At U append X. The call U R a X supplies a with two operands both headed by R, possibly on different stacks. Since R hits, each operand hits. By [selective replacement](../formal/FrontierResearch/SingleHead.lean) in a y a both argument positions can be replaced by these two terms while preserving the hit. Thus t R a is late. All remaining a's preserve validity.

Now [SingleValid.closed and composition](../formal/FrontierResearch/SingleValid.lean) give the stated contradictions. They use readback from closed β or the particular open test as appropriate. In particular they never infer a closed representation by cancelling a fresh input.

## Evidence and scope

[The test](../formal/FrontierResearch/SingleShortBlock.lean) indexes r by its predecessor. Its recursive cases describe exactly LD at the beginning or just after DD, followed by any L or LD blocks, with the additional starting patterns LDD at (0,1) and any prefix followed by LDD at that count. [Independent string and head controls](2026-12-14-single-short.py) compare this with the last-run description and test the two readbacks on small trees. The [360 limit cases](../results/single-short.txt) are UNKNOWN. The finite search proves no exclusion. [C068](2026-12-14-single-one.md) handles the converse from a gain test at m=1. The general [Q004](../research/questions/Q004.md) remains **open**.
