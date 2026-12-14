# Why LLDL fails with two trailing copies and no leading copy

14 December 2026 · [Issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69) · [Lean statement](../formal/FrontierResearch/SingleHitDecision.lean)

For K and U a b x → b ρₐ(x) a a, suppose the literal word starts LLD,
has no DD and ends L. Read it from x outwards with L(v)=a v and D(v)=v a.
Then **closed exchange and open composition are both impossible**.
In particular the pair fails the [closed β basis test](../research/problem.md).

This family passes the prefix, final balance and suffix checks that suffice
[with one leading copy](2026-12-14-single-cycle.md). It includes words
with arbitrarily large excess of L over D. Even a large supply of closed
projections therefore cannot repair the obstruction.

## A hit can be replaced

Use the deterministic grouped head steps of [SingleTrace](../formal/FrontierResearch/SingleTrace.lean).
F is the fresh payload and X the other inert name. Write “hit” for a term
reaching head F on its own, with any number of operands. A hit stays a
hit on further application. By “bare” we mean the atom with no operands.

On a path to bare X or U, any marked hit subtrees may be replaced by
arbitrary terms. To see this, relate an unchanged tree to itself, a hit
to any term, and applications componentwise. On each head step either
a hit is already on the head spine or the new tree makes a corresponding
step, preserving the relation. In the U case the relation is copied
through the entire body. The first alternative would make the starting
term a hit, impossible by determinism. At either terminal atom only
the unchanged case remains. Thus if y supplied with j hits reaches a
bare X or U it does so with **any** j operands.
[SingleHitReplay.again](../formal/FrontierResearch/SingleHitReplay.lean)
does not require the replacements to normalize.

## The invariant and the one exceptional call

Extend [SingleValid](../formal/FrontierResearch/SingleValid.lean). “Large”
means reaching X with at least two operands. “Later” means reaching
head F after supplying some number of X's, possibly zero. These properties
survive further applications. In the new least predicate Safe the following
terms are admitted.

- All atoms, every large term and every term satisfying Later.
- p q when both terms are safe and, if q reaches bare F, p can reach
  neither bare X nor bare U.
- A predecessor of a safe term under one head step.
- U v q if the contractum on every next input is safe, including
  inputs outside the predicate.
- U (a v) a when a reaches bare U and v reaches bare F.

The last clause is needed at the first LLD. To check that it preserves
safety, set B=a v and Q=ρ_B(y) with y safe. Let J and D count L and D
and put N=2J+D+1. Then Q z reaches y followed by N hits for every z.
Indeed in reverse order each L replaces an operand e by ρ_v(e),v,v.
All three are hits since ρ starts in v. Every D puts B on the stack,
where the preceding L immediately uses it. The final L ensures the
first reversed step replaces z. Moreover Q alone reaches a partial U v q,
and the contractum at each z reaches this same form y S_z, with S_z
a list of N hits. This last detail is proved at the level of the
[contractum](../formal/FrontierResearch/SingleHitEmit.lean).

Write ρ_Q(B)=Q z, possible because the word ends L. The special
call runs as follows.

    U B a y → a Q B B →* B ρ_Q(B) Q Q
            →* Q z ρ_v(Q) v v Q →* y S_z ρ_v(Q) v v Q.

Let l be the first N+2 operands, namely S_z,ρ_v(Q),v. They are all
hits and the last two operands are v,Q. Suppose the displayed final
term were unsafe. For any j≤N+2 the following cases show that y on
j hits can reach neither bare X nor bare U.

- At X, replay with the corresponding prefix of l. At least two
  operands remain, giving a large term.
- At U with j≤N+1, the next two operands are hits. On one further
  input U selects the second as head. This gives Later, which persists
  through the rest of the stack.
- At U with j=N+2 the last two operands produce U v Q. At any next
  input t the contractum is Q ρ_v(t) v v. It reaches y on N+2 hits,
  hence bare U by the same replay. The universal clause applies.

Thus y on up to N+3 hits is safe by successive ordinary applications.
In particular Q is safe by the universal clause at its exposed partial
U and the backward clause, since the contractum reaches y on N hits.
As Q stops at a partial U it cannot reach bare F. Append it to y on the
N+3 hits to obtain the contradiction. [SingleHitPrefix](../formal/FrontierResearch/SingleHitPrefix.lean)
and [SingleHitSpecial](../formal/FrontierResearch/SingleHitSpecial.lean)
use double negation at the required preservation statements.

## Ordinary steps and the closed conclusion

For an ordinary U call the first argument a is safe and cannot reach
bare F. If a avoids both bare X and bare U, ordinary application suffices
inside ρ. At X the first D yields a large term, and subsequent L and LD
pieces preserve safety and inability to reach bare F. At U the first
LLD gives a (a v) a. If v reaches bare F, use the special clause after
reducing the outer a. Otherwise ordinary application suffices. All later
L and LD pieces take safe inputs unable to reach bare F to terms with
the same properties by stopping at partial U's.

The last L makes the middle term a q. If it reaches bare F, applying
a second parameter at X to the middle and first trailing copy is
large. At U the first trailing a is selected after another input. It
is applied first to an extension of a q, itself a hit, so the hit of
a q persists by [SingleHead.transport](../formal/FrontierResearch/SingleHead.lean).
This is the pairing argument of [SinglePairing](../formal/FrontierResearch/SinglePairing.lean).
The final a is safe and cannot reach bare F. The extra backward clause
respects forward steps by determinism, and the new partial clauses
cannot apply to K p, U p or X p. Consequently the
[stuck inversions and preservation](../formal/FrontierResearch/SingleHitValid.lean) hold.

A closed representative of λf x.x f would give a closed p with
p F X reaching X q and q reaching bare F. The closed p cannot reach
X. If it reached U, p F X would stop at U F X. Thus p F X is safe.
Safety at X q precludes q reaching bare F. For open composition
replace the two older names by X. Now p F must reach X q, q must
reach X t and t must reach F. Neither X nor U is possible at p, and
two inversions give the contradiction. These
[readbacks](../formal/FrontierResearch/SingleHitTargets.lean) use
β-conversion on fresh inputs in the necessary direction alone.

## Checks and limits

After building SingleHitDecision, run
`python3.12 -Bu notes/2026-12-14-single-hits.py`. The
[independent predicate](2026-12-14-single-hits.py) matched the Lean
test on 32,767 words through length 15, with 376 matches. There were
6,642 direct paths over 54 words checking the hits, the U restart
and the X alternative. Dropping the final L in LLDL exposes the
input before any trigger. In LLDDL a D insertion survives. In each
case one operand after the trigger is outside the hit predicate.
Of 2,865 small program probes, 54 capped runs are UNKNOWN.
See the [counts](../results/single-hits.txt). No negative conclusion
uses a search cutoff.

Which of the remaining words with no leading copies admit the two
open constructions? The [arbitrary-tree question](../research/questions/Q004.md)
remains **open**.
