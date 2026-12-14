# A leaf test given any depth above one

Take the [closed β convention](../research/problem.md) and

    K u v = u                 U a b z = b (a z) R[z].

R is any nonempty binary application tree on z. Write [d]x for K nested d times around x. A wrapper E_d is a closed K,U tree with E_d x =β [d]x under a fresh binder. Write ℓ for the number of operands of the leftmost z in R.

**Theorem.** Provided some E_d exists with d ≥ 2, this is a basis precisely when R has a leaf at odd depth. Depth counts edges from the root of R, so the single leaf has depth zero. The hypothesis can be replaced by the [net gain condition](2026-12-14-single-gain.md). Existence of a witness is open in general.

[SingleParity](../formal/FrontierResearch/SingleParity.lean) proves the result. In the negative direction, if every leaf has even depth, all occurrences in the body match the depth parities of their respective input positions in U a b z. So do the occurrences retained by K. A marked final argument to a closed tree starts at odd depth and cannot become a bare head. See [SinglePath.odd](../formal/FrontierResearch/SinglePath.lean).

## From a large wrapper to a small one

Write W(a,b) = U a b. Two wrappers of depths p,q give depth p+q−1 by W, provided the sum is positive. Also

    J = W(U,U (K K))           J x = x R[R[x]]
    V = W(K,K K)               V x = K R[x]
    W(K,V) x = R[K x].

Thus W(E,J) subtracts two from the depth of E when possible. An even depth reaches two. An odd depth ≥ 3 reaches three, then combining E₃ with K and the successive results produces every positive odd depth. For odd ℓ the last display appends ℓ−1 operands to x after K consumes one. W(E_{ℓ+2}, W(K,V)) therefore gives E₂.

A wrapper E₂ suffices by [the closed projection theorem](2026-12-14-single-tail.md). In fact W(E₂,K) exposes a lambda after its first two arguments and acts as E₂. This proves the closed representation by opening that lambda under a binder. No η inference is used. See [SingleRear](../formal/FrontierResearch/SingleRear.lean).

## Even head arity

Here E₃ and E_{ℓ+1} are both available. All equations below are β conversions with the displayed arguments supplied. First construct composition of three operations and right application as follows.

    G(f,g,h) = W(h,W(g,W(f,E₃)))             G(f,g,h) x = f (g (h x))
    T_A(c) = W(U (K A),U (K c))              T_A(c) x = x A R[c] R[R[x]]
    B = W(K,W(K,E₃))                        B (x a) R[a] = K² (x a)
    L(a) = W(U,T_B([ℓ]a))                   L(a) x = x a.

The first formula uses the three extra operands to cancel the three K layers. In the last formula R[[ℓ]a] gives a. The two operands following U x B a cancel its two K layers. To implement a pair, put

    A = G(U,U U,G(U (U (K B)),U,E_{ℓ+1}))
    H = W(L(K),E₃)
    C = G(U A,U (L(H)),L(E₃))
    P = G(C,U,A).

Expanding G gives A z = U (L(z)), P z = G(A z,L(H),A), and P z a = G(L(K),L(a),L(z)). Thus P z a f = f z a K. The final K matters. See [SingleTriple](../formal/FrontierResearch/SingleTriple.lean).

## Read a specified occurrence

Define D(u,v) = K (P u v). Appending K,E₃,K to D reads u. Appending K,K K reads v. These two lists have opposite length parities. Put

    M₀ = K
    M_{j+1} = G(L(W(K,W(Mⱼ,E₃))),U,P).

Then M_{j+1} z a = Mⱼ D(z,a). Reading the payload u from Mⱼ u always needs an odd number of operands. At zero append K. At a successor append K, recursively read D(u,K), then use the three-operand left projection.

For capacity N at least the number of leaves, replace each leaf of a subtree S by M_N z to obtain its value v(S). Its payload d(S) is z at a leaf and D(d(A),v(B)) at S = A B. Inductively v(S) = M_{N−ℓ(S)} d(S) because the left child has at least one spare marker layer. To follow a path from a payload, each left step uses the left projection, each right step the right projection followed by reading the child marker. Each step therefore costs an odd number of operands. From v(R) the first read and an odd-depth path together need an even number.

There is a closed program for v(R), namely G(L(K),V,M_N) acting on z. Given a program Q, the operation G(L(b),L(a),Q) appends a,b to its output. Append the whole even list in pairs. This gives I z = z, and G(K,K,I) gives the desired depth two. The Boolean in [SingleBinary](../formal/FrontierResearch/SingleBinary.lean) records whether one extra operand is pending. [SingleLeaf](../formal/FrontierResearch/SingleLeaf.lean) proves the capacity argument and handles both edges separately.

## Checks

Run `python3.12 -B notes/2026-12-14-single-parity.py`. The [whole-rule reducer](2026-12-14-single-parity.py) checks all 61 odd paths for even head arity through six leaves **with E₃ supplied**. The [remaining runs](../results/single-parity.txt) use the [closed chain construction](2026-12-14-single-chain.md) with K,U alone. The required search for the first nontrivial wrapper remains open, already for R = (z z) z.
