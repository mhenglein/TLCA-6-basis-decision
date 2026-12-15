# Internal review of the square and receiver tests

15 December 2026. Worker changes above
[4506cfc](https://github.com/mhenglein/TLCA-6-basis-decision/commit/4506cfcae8484674a437071f053ab6661b4f64d4).

The read-only AI reader `balance_reader` read C085 and the two
mathematical notes before inspecting the Lean source. It found no
substantive mismatch in the proof of the two tests. Its review is
separate from the author's one-thread build, exact axiom check and
fresh kernel replay. This is not external peer review.

The [note](../notes/2026-12-15-linked/balance.md) now makes these
distinctions explicit.

- The event and encounter exclusions are strict below N. The
  self-pass location and uniformity tests can use a pass cost at
  most N. The latter uses either a continuing maximal certificate
  with its additional hypotheses or the square-specific comparison,
  liveness and fence conditions.
- The proof crosses only maximal receivers before the neutral one.
  `AtLoss` retains the fold and the cost, without a separate list of
  those receivers. A fold may contain neutral walks. It is a head
  path in the zero-lift case.
- Both the primitive U conclusion and the residual pair require
  `TakesEnd`. The three new route costs sum to strictly less than N.
  The activation is bounded separately by j+m. Shortening a term or
  list can change costs and operands.
- The residual stacks are existential. No constructed open example
  or closed-basis conclusion follows. Other receiver branches and
  Junction remain open.

The independent exploratory reader `flatfresh` also checked the
boundary between A(A(t)) and R(A(t)). The lane construction for
A(A(t)) uses the unary U on A(t). R(A(t)) instead has the operator
A(t) with two slots. Its route bound of zero by `tripleFee` and
`laneBound` allows equality. Treating it as an instance of the same
exclusion would be an error.
