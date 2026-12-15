# Slow trailing arguments in a first event

15 December 2026 · [route](clock-route.md) · [notation](README.md)
· [comparison](comparison.md).

Write E → S → D for a first pair of cost N = i+j on y, with q = Q(y)
and w = R(y). No pair costs strictly less than N. A slow term p
satisfies `After p q`. Every activation of p yields an activation of
q on some list at no greater cost. This includes q and w. Early means
the negation of this property. A proper head reduct of q is early,
since otherwise each activation of q would give a cheaper activation
of q by stripping the steps and using the property. This contradicts
liveness by induction on the cost.

Record the **sum** of the costs on a route to a selected y. A hit
has cost zero. A left edge pushes its sibling and a right edge adds
the actual pass cost. At nonnegative gain a head step either starts
at a root hit or leaves the same route endpoints and saves exactly
one. Indeed in the operator use induction or strip the first step
of the right-edge pass. At K the retained operand has one less step.
At U the specified walk through the body has precisely the remaining
cost before entering the chosen operand. A hit higher up the operator
spine would have more operands than we started with. The route can
always be followed by the original activation on D.

An upper bound d for y in p means every such activated route of cost
strictly below N in p has gain at most d. This includes the
[positional bounds](README.md). If Q(p) and R(p) differ from y, then
the same bound holds in R(p). Split the route into a walk to p and
the rest. The walk cannot gain before the first event. In particular
w and R(w) both have bound zero.

**Trailing argument test.** Suppose a proper head reduct of q is
p z₁ … zₕ and each zᵢ is slow, at least as large as y and has upper
bound d+h−i, where d ≤ |S|−|D|. Then p is early and the selected
route in p starts on z₁,…,zₕ,S and ends on D. If p has upper bound f,
then h+|S| ≤ |D|+f.

Indeed transfer the original second passage to the reduct at cost
strictly below j. The square cannot return y by the return test.
At the rightmost application a root hit is excluded by size. A
nonnegative passage into the last child would make the application
slow by C085. A loss of at least one cannot be recovered to the
required gain by the bound on that child. Thus the route stays on
the left. The remaining operator is early, since two slow children
would give a slow parent. Strip the remaining arguments in the same
way. Each step adds one to the required gain and to the permissible
bound on the next child.

For example the head path

    q →⁺ y (K y) R(w) w

forces a pass by y on K y from R(w),w,S to z,D for some z, of cost
strictly below j−1. Indeed the two trailing arguments satisfy the test.
The selected route cannot stay at the operator y, which would give too
many operands. In K y the selected route must enter y on the right
since y is live and hence is not K. That last step removes one, so
the preceding pass must gain one and |S|=|D|. This excludes the path
in the Flat alternative of the [comparison](comparison.md). Since y
is live, such a maximal passage would need a cheaper encounter or a
direct neutral walk on K y. The former violates Flat and the latter
requires a two-argument U head. It does not exclude a Junction.

See [Trail](../../formal/FrontierResearch/SingleLinked1215Trail.lean), especially `tick`,
`throughTriple`, `threshold`, `tally`, `exactK` and `boundary`,
and [noBoundary](../../formal/FrontierResearch/SingleLinked1215Flat.lean). The state displayed is a
conditional obstruction. No realizability of that state is assumed.
