# The right-associated triple is incomplete

15 December 2026 · [Issue 69](https://github.com/mhenglein/TLCA-6-basis-decision/issues/69)
· [question Q004](../../research/questions/Q004.md)
· [main declarations](../../formal/FrontierResearch/SingleLinked1215Conclusion.lean)
· [all four-copy bodies](census.md)
· [verification](README.md#scoped-verification).

Let K = λa b.a. Application associates to the left. Consider

    U = λa b z. b (a z) (z (z z)).

**K and U do not form a basis for closed terms up to β-conversion.**
In fact they cannot represent λf x y.f. Replacing the last
argument of b by (z z) z gives a basis by [C076](../../research/claims/C076.md).
The order of association matters even though the leaf word is the same.

The [exact closed test](net.md) gives a stronger statement. Let F
and X be distinct inert names. Apply a closed K,U
program D to F and then to n copies of X. Some D gives F with
m residual arguments if and only if n ≤ m+1. This holds both for grouped head steps
and for β-conversion. In particular only n = 0 and n = 1 allow
bare F. The [proof](../../formal/FrontierResearch/SingleLinked1215Net.lean) gives a program
for every allowed pair.

## Why the last case fails

Write Q(t) = t t and R(t) = t Q(t). A pass by p on x from
E to S follows p x, with the next operands listed in E,
until it reaches a copy of x on S. It stops before inspecting
that copy. A pass can consume stack entries, push new ones,
or do both. Activation on S requires reaching the bare inert
name X with no operands by following an X **in the selected
term itself**. The raw terms and operands may contain either
of two distinct inert names X and F. See the
[formal definitions](../../formal/FrontierResearch/SingleFollow.lean).

**Linked-pass bound.** If t passes Q(t) from E to S, t passes
t from that same S to D, and the final t activates on D, then
|E| ≤ |D|. The terms, lists and run lengths are arbitrary.
No hypothesis bounds the size of a program or its running time.

Both linkage and origin matter. For example take t = K and
E = [K,K,X,K]. K passes Q(K) to [K,X,K] and then K to [X,K].
Now K X K → X. This gains two but selects an external X on
the stack. The [formal control](../../formal/FrontierResearch/SingleLinked1215Base.lean)
proves that K itself is dead. The [seed](../../formal/FrontierResearch/SingleLinked1215Probe.lean)
gives an activated linked pair with both gains zero, as checked
by [sharpLinked](../../formal/FrontierResearch/SingleLinked1215Sharp.lean). Separately,
the [6,348-step control](constant.md#4-a-zero-gain-example)
gains one entering Q(t) and loses one by pushing the right
child to enter the left child. This latter walk selects the
middle copy of t. It is a control for the contact argument,
not an example of the two linked passes.

The reason a local argument is insufficient is that, in
b (a z) (z (z z)), the last z sits at the end of two right
edges in its triple. A maximum on each edge separately would
give room to project. But the two edges use exactly the same
operator and share their intermediate list. A descent on
cost forces any attempted gain to pass through an operator
that acts on arguments like a finite chain over K. When an
operand acts as K, taking its triple repeatedly cycles through
three possible behaviours. Only one can pass an argument.
Using this observation twice forces two neutral walks at the
same application. The self pass then prevents the only overlap
that could separate those walks from a dead endpoint.

Here is the proof with the earlier lemmas located by step.
The [last argument](soft.md) gives the details of the cycle,
the two walks and the contradiction.

1. [C085](../../research/claims/C085.md) bounds an activated
   pass by one unless there is a shorter positive event.
   At a first such event, a neutral walk followed by a maximal
   peak is forced. See [the cost induction](clock.md) and
   [the two alternatives](cancel.md).
2. Compare the passages of the same operator on the two
   inputs. The ordinary alternatives give an impossible
   self pass at R(U x) by [the pivot argument](regular.md).
   The obstruction to cancellation is a neutral walk into
   a pending passage, called a [contact](contact.md).
   Use the [constant test](constant.md) to force a unary U
   at the critical contact. The [occurrence test](variable.md)
   and [two-input guard](inner.md) leave only its first copy.
3. The [receiver analysis](layers.md) gives a nonempty
   chain over K. [The last exclusion](soft.md) rules out all
   lengths at once. Thus no event exists. The [final comparison](../../formal/FrontierResearch/SingleLinked1215TwoInputs.lean)
   uses the C085 bound on each pass to remove the auxiliary
   gain and clock conditions.

## From passes to closed β

[Complete](../../formal/FrontierResearch.lean) means that every
closed pure λ-term is β-convertible to a finite application
tree over the given closed rules. The conversion permits
congruence, including under abstraction. It has no η rule.

The [head obstruction](../../formal/FrontierResearch/SingleFollowHead.lean)
extracts from completeness a pass on X from [F,F] to [].
It must gain two. [C085's projection lemma](../../formal/FrontierResearch/SingleRightEvent.lean)
would therefore give an event. This proves incompleteness.

For this row the [projection criterion](../../formal/FrontierResearch/SingleCriterion.lean)
is an equivalence. Its shape condition holds because the
outer name is b. Its trailing list after the first block is
empty. Thus completeness is equivalent to representing
λf.K (K f), β-equivalent to λf x y.f. By the
[exact trace test](../../formal/FrontierResearch/SingleProbe.lean)
this in turn is equivalent to a pure program P on K,U with
P F X X →* F in grouped head steps. Neither exists.
[noBetaProgram and missingFirst](../../formal/FrontierResearch/SingleLinked1215Sharp.lean) also
exclude the β-conversion P F X X =β F and representation of the
literal closed term λf x y.f.
The two choices of names in these statements are deliberate.
The obstruction tracks X through an operand list of two F's.
The trace test names the returned argument F.
No inference from a positive open pass to a closed program
is used.

**Corollary.** Put R = z (z z). For every positive integer k,
K with U a b z → b (a z) R₁ … Rₖ, where each Rᵢ = R, is incomplete.
The case k = 1 is the result above. The cases k ≥ 2 were proved
in [C083](../../research/claims/C083.md). In its
[Lean statement](../../formal/FrontierResearch/SingleCycleLists.lean)
take n = k − 2. [allRightTriples](../../formal/FrontierResearch/SingleLinked1215Net.lean)
combines the results. The argument does not concern arbitrary
trees substituted for R.

## Four copies of the last argument

Let a,b occur once each and z four times in a binary
application body M. Take U = λa b z.M and keep K fixed.
By [C080](../../research/claims/C080.md) and the exclusion just
proved, the complete bodies are exactly these.

* For either order A,B of a,b, use A P₁ … Pₘ (B Q₁ … Qₙ z)
  with m ≥ 1 and n ≥ 0. Each block is a nonempty binary
  application tree of z's. The blocks contain three z's in total.
* The four additional bodies are b z (a z) (z z),
  a z (b z) (z z), b (a z z) (z z) and b (a z) ((z z) z).

For the first family use [C041](../../research/claims/C041.md).
For the next three bodies use [the earlier witnesses](../../formal/FrontierResearch/SingleFourWitness.lean).
The last is the left triple of C076. The converse is precisely
[SingleFourth.reduce](../../formal/FrontierResearch/SingleFourth.lean)
after deleting its impossible final disjunct. Both directions
appear in [four](../../formal/FrontierResearch/SingleLinked1215Conclusion.lean).

For each order, the combined list of blocks has length 1, 2 or 3.
At length 1 there are two associations of the three leaves.
At length 2 there are two orders of sizes 1 and 2 and two cuts
into the outer and inner lists. At length 3 there are three
cuts. The split is unique for any body because the non-z
letters identify the two spines. This gives 2(2+4+3)+4 = 22.
There are 42 binary tree shapes on six ordered leaves and
6 × 5 placements for a,b. Thus **22 of 1,260 work and 1,238
fail**. The [checked census](census.md) proves the same counts
in Lean and independently compares [each body](../../results/linked-census.tsv)
with the earlier classification.

[Q004](../../research/questions/Q004.md) at arbitrary
multiplicity remains open. The result does not classify
four copies of a different binder or other choices of the
fixed primitive. It does not decide a βη variant.
