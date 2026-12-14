# An odd prefix can create a projection

Fix U t b x = b {t}ᵐ (t x) t where braces denote m successive operands. For every **odd** m ≥ 1 this gives a basis with K. The [general criterion](2026-12-14-single-project.md) asks for projection depth two in this case.

Write [i]x = Kⁱ x, W(a,b) = U a ([m]b), F_z = U z, H = [m+1]U and A = [m+1]K. Then

    W(a,b) z = b (a z) a
    F_z H w = F_z
    F_z A w = K z.

All equations hold by β-conversion. The final w in either of the last two equations is arbitrary.

Let Q = W(U,U H). Then Q z w gives F_z followed by m copies of H and then H U, H and w. Since m is odd, every pair of operands begins with H. Thus Q z w = F_z. The same pairing works with any other term in place of U in the operand H U. Put L(g) = W(g,Q), M(g) = W(L(g),U H). This gives

    L(g) z = F_{g z}               M(g) z w = F_{g z}
    L(g) z A c d = g z             M(g) z w A c d = g z.

For m ≥ 3 odd, build T from U by nesting these operations so T z consumes m copies of A and one arbitrary operand, giving U z. For m = 3 take M(U), for m = 5 take L(L(U)), then add an outer M to move from m to m+4. In this induction only the number of operands to be consumed changes. The rule itself and the definitions of A,H stay fixed.

Now take D = W(T,U A). Then D z = T z {A}ᵐ (A T) A. The exceptional A T occurs in the final arbitrary position of the block. Therefore D z w = U z A w = K z.

At m = 1 instead let D = W(K,L(K)). Then D z w = U (K² z) K w = K z. In both cases take W(K,D), whose action on z gives D (K z) K = K² z. This final call is useful because it gives the wrapper directly, with no cancellation of an input.

[SingleOdd.complete](../formal/FrontierResearch/SingleOdd.lean) uses the existing two-wrapper construction to obtain closed completeness. The [checker](2026-12-14-single-arity.py) contracts the actual expressions on distinct names for every odd m through 49. See the [sizes and steps](../results/single-arity.txt). A separate approach also obtained witnesses by iterating a transformation on U v and counting wrappers in pairs. Only the shorter construction above enters the Lean proof. The argument uses oddness for pairing and leaves the positive even counts to a [different construction](2026-12-14-single-even.md).
