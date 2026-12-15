# Does a maximal pass consume its next input unconditionally?

15 December 2026 · [previous route](press-route.md).

Test a uniform consequence of the wall calculation. Suppose p has a
maximal certificate at the stack starting in z, with z in Wall(t).
If p z is outside Wall(t), try to rule out every pass by p on its first
external argument, even on a different list. Allow an alternative p′
obtained by replacing arbitrary wall subterms, and also changing the
erased argument in a saturated K redex.

Simulate a step on p by a step on p′ unless the original is blocked.
In the binary U case of the certificate use the fold of the receiver
application to propagate the absence of a wall to the smaller component.
Then a pass in the alternative has just two possible paths. The inner
one needs a pass by that component. The terminal one needs a pass by
the receiver after the new argument has been supplied to the component.
Make both exclusions uniform in the replacement. Test against the
guarded input with a unary K in the first slot. Do not replace an
unmarked active y by Q(y) without showing that the replacement is
allowed.
