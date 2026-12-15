# Counting the four-copy bases

15 December 2026 · [Proof of the last exclusion](answer.md)
· [Plan](census-route.md) · [All 1,260 verdicts](../../results/linked-census.tsv)
· [Run the checks](README.md#scoped-verification).

Take K and U = λa b z.M, where M is an applicative binary tree
with a and b once each and z four times. Count literal bodies with
the binder order fixed. Application associates left. Equivalence
for representation is β-conversion of closed terms, without η.

**Exactly 22 bodies give bases and 1,238 do not.** The
[Lean decision theorem](../../formal/FrontierResearch/SingleLinked1215Catalogue.lean) and
[cardinality theorem](../../formal/FrontierResearch/SingleLinked1215Tally.lean) are consequences
of the unbounded [classification](../../formal/FrontierResearch/SingleLinked1215Conclusion.lean).
The finiteness here is a restriction on M. The program built from
K and U can have any finite size.

## Sharpness and the missing term

The linked bound is attained. Write C₀ = K and Cᵢ₊₁ = K Cᵢ.
The [seed t](../../formal/FrontierResearch/SingleLinked1215Probe.lean) has the property that
if w reduces to t then t passes w leaving the entire operand
list unchanged. Also t w reduces to w. First take w = t to get
t t →* t. Then use both w = t t and w = t for the two passes,
each with the list [C₇]. The final t on [C₇] reaches bare X,
which cannot have come from C₇. This proves
[sharpLinked](../../formal/FrontierResearch/SingleLinked1215Sharp.lean). A single activated
pass can gain one, as K X F → X shows. Even if its operator
must itself be live, `liveMaximum` supplies such a pass.

For the right triple, let p be any pure tree over K and U. By
[bare](../../formal/FrontierResearch/SingleTrace.lean), a
β-conversion p F X X =β F would give a grouped head path to F.
Here the terminal F is an inert variable with no arguments.
The path is impossible by `noClosedProgram`. The statement
[noBetaProgram](../../formal/FrontierResearch/SingleLinked1215Sharp.lean) therefore rules out
the β-conversion itself. The closed projection statement
`missingFirst` also follows directly from `noDepthTwo`, since

    λf.K (K f) →β λf x.K f →β λf x y.f.

The two displayed steps use reductions under binders. Neither
uses an η rule or an assumption that agreement on arguments
implies equality of closed functions.

## Exactly the positive rows

The [earlier reduction](../../research/claims/C080.md) and
the new exclusion give two families. In the first, pick either
order A,B of a,b. Use a nonempty list P of nonempty z-trees and
a possibly empty list Q of nonempty z-trees. Form

    A P₁ … Pₘ (B Q₁ … Qₙ z).

The blocks in P and Q contain exactly three leaves between them.
At one block there are two associations. At two blocks there are
two size orders and two choices for the positive length of P.
At three blocks all blocks are leaves and there are three choices
for the length of P. That gives nine trees per order.

In Lean, `SingleRetract.row i ps qs r` sets P = ps ++ [r]
and Q = qs. Thus r is the **last outer** block. The proof of
`coversSplits` first fixes the size of r, then distributes the
remaining leaves between ps and qs. The four further trees are

    b z (a z) (z z)        a z (b z) (z z)
    b (a z z) (z z)        b (a z) ((z z) z).

[Catalogue](../../formal/FrontierResearch/SingleLinked1215Catalogue.lean) proves both directions
and verifies by decidable syntax equality that the resulting list
has 22 entries and no duplicates. In particular `listedExactly`
says that a row is on this list precisely when it is in the stated
domain **and** its basis is complete. Apply `fourInput` first. When
it returns true, `acceptsFour` decides completeness by `decideFour`.
A false domain check carries no negative verdict.

## All inputs and their counts

For a body c let w be the word read left to right after deleting
z, and d its number of z leaves. [Universe](../../formal/FrontierResearch/SingleLinked1215Universe.lean)
enumerates bodies with these data. At a fork choose i,j and give
the left child the first i letters of w and j copies of z. Give the
rest to the right child. The recursion argument n bounds the total
number of leaves. Each child of a genuine fork has fewer leaves
than its parent. A cut with an empty child contributes nothing.

The soundness proof reads off the word and z count at every fork.
For completeness, recover the cut from the left child and apply
induction to both children. This also proves disjointness across
cuts. Pairing distinct left and right children is injective, and
a leaf cannot also be a fork. Thus there are no repetitions.
Taking n = 6, d = 4, and the two disjoint words ab, ba gives
`allFour`. The theorem `allFourCover` proves exact coverage.

For fixed w of length a, the count V(a,d) is independent of its
letters. Set V(0,0) = 0. Add one for a leaf when a+d = 1 and
sum, over 0 ≤ i ≤ a and 0 ≤ j ≤ d, the products

    V(i,j) V(a−i,d−j).

Terms with an empty child vanish. The remaining factors have
strictly smaller total size. The table is consequently forced.

| Older letters (rows) and z leaves (columns) | 0 | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 1 | 1 | 2 | 5 |
| 1 | 1 | 2 | 6 | 20 | 70 |
| 2 | 1 | 6 | 30 | 140 | 630 |

[Tally](../../formal/FrontierResearch/SingleLinked1215Tally.lean) checks each of the fifteen
recurrences by reduction and proves the table correct for every
sufficient n by induction. It handles the empty-child products
separately. The two orders give 2 × 630 = 1,260. The accepted
sublist is a permutation of the 22 positives. The complementary
filter contains exactly the incomplete inputs. Subtracting gives
1,238, with distinctness proved for both lists.

## Independent comparison and failed attempts

The [Python check](census.py) uses a different enumeration. In an
eleven-symbol preorder word mark five positions as forks. Starting
with one free position, a fork increases the number of free positions
by one and a leaf decreases it by one. The first zero must come at
the end. This yields 42 shapes. Assign the positions of a and b
in 6 × 5 ways. The positives are generated by cutting the whole
block list, independently of the split by r.

The script compares each body to the
[earlier classifier](../2026-12-14-single-fourth.py). All 22
positive and 1,237 negative verdicts agree. The only earlier
`open right` becomes negative. The [runner](verify.py) also
evaluates the Lean functions on all inputs, compares the complete
sorted outputs including multiplicities, and checks five outside
the domain. These computations test the implementation. The Lean
proof imports no test output.

Directly reducing the whole count exceeded the default heartbeat
limit. I stopped a second kernel reduction when its memory use grew
past 3 GB. Neither run gave a verdict. The small verified table above
replaces both. A first library proof of permutation used classical
choice. The final `matchRows` removes a matching head from the
second list and proceeds by induction instead. See the
[exact axiom lists](../../results/linked-axioms.txt).

The count leaves [Q004](../../research/questions/Q004.md) open at
arbitrary multiplicity. None of the five failed domain checks decides
a new case outside this class.
