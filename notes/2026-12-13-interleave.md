# When the longest final run supplies composition

13 December 2026. Codex TLCA-6, base f80595f, [issue 12](https://github.com/mhenglein/TLCA-6-basis-decision/issues/12). Ordinary β proof extending the [repeated-pair case](https://github.com/mhenglein/TLCA-6-basis-decision/blob/3e3ee77f31616cc8b240451c79f9fbcd28529e42/notes/2026-12-13-interleave.md).

## Claim and example

Let the input contain I, K and T, with I x = x, K x y = x and T y x = x y. Suppose a chain on the last parameter x projects to a word on two distinct earlier parameters p,q of the form

    p q^(b₁) p q^(b₂) … p q^(bₘ),

where m ≥ 2, the bᵢ are nonnegative, and b = bₘ is strictly larger than every preceding bᵢ. Then the set is complete. Projection fills every other earlier parameter with I. The word acts on x by nesting, from outside to inside. This test is for chains without side branches.

For p q p q q, the counts are 1 and 2. The body is p (q (p (q (q x)))). The proof works more generally for (p q)ᵃ qᵈ with a ≥ 2, d ≥ 1. Taking away the extra final run changes the answer for I,K,T and this single rule. With d = 0, [matching blocks](2026-12-13-powers.md) rule out composition. The case of a single p is already covered by [two blocks](2026-12-13-word.md).

One cannot simply allow arbitrary lambda terms for p,q. For p q p q q take D = λu v w.v, p z = z K and q z = λt.t (z D) (f (g z)). Then p (q z) reduces to z D. Applying the pair twice to q x gives q x D D, hence f (g x). But the definition of q already uses composition. Below we produce expressions from the input.

## Operations and plan

Write W(U,V) for the expression that fills the p and q slots with U and V before supplying x. A word U V describes the action x ↦ U (V x). The empty word is I. As in the two-block proof, equations between words mean β-conversion on a fresh argument. Substitution permits their use in longer words. Each input to a constructor uses the actual expression constructed for it. No equality before application is inferred.

We will make two operations that append T and K to any available word. This suffices to select two of the operations in the original pattern. Concatenation is never assumed available.

Let L(U) be the expression T applied to the representative of U, and P = L(I). Call such actions wrappers. The only cancellations needed are

    L(U) K = I,     L(U) T = U,     P K = P T = I.

Write L⟨j⟩(U) for j nested wrappings, not j repetitions. A K after fewer than j copies of T discards this entire wrapper. Exponents on words denote repetition.

Put r = m-1, n = ∑ bᵢ, and l = n-b. Two useful exponents for any available X are arbitrarily large powers of m and arbitrarily large multiples of r. The operation W(–,I) multiplies the exponent by m. Starting at I and iterating W(–,X) changes an exponent z to mz+n. After a multiple of r iterations the exponent is 0 modulo r, and the exponents grow without bound. Below we choose only exponents constructed this way unless another construction is specified.

## 1. Remove a prefix

If U acts as K^r V, obtain V T^d for any d ≥ 0. Take u a power of m with u > d and put j = bu-d. Evaluate

    W(L⟨j⟩(U), T^u).

The i-th wrapper for i < m is followed by bᵢ u copies of T, fewer than j. Its residual depth j-bᵢ u is positive, so it survives as one wrapper. The last wrapper takes j copies of T, exposing U and leaving d copies of T. Its r predecessors each encounter one K from U and vanish. This proves the operation. We may remove any positive multiple of r leading K's, adding the desired T's at the last removal.

## 2. Prepare repeated wrappers

Fix any wrapper F, including a nested one. For any available exponent t of the two kinds above, any s ≥ 0 with s congruent to -l t modulo r, and any d ≥ 0, we can make

    K^s F^(bt) T^d.

Choose an arbitrarily large available exponent q divisible by r. In W(K^q,F^t), after every K block except the last there are bᵢ t wrappers. They consume as many K's in the next block, since q is large enough. Thus the action is K^(m q - l t) F^(bt). By the congruence, step 1 can leave s initial K's and append d copies of T.

In particular we can make K^s P^c for every s divisible by r and every c ≥ 0. Use F = P, take t a sufficiently large available multiple of r and append bt-c copies of T.

## 3. Prepare one wrapper

For any wrapper F, any v ≥ 0 divisible by r and any c ≥ 0, we can make

    K^v F P^c.

Choose a positive multiple R of r with C = bR-1 ≥ c. Take t a power of m at least R. Put N = bt and h = t+(b-1)R-1. Then h is divisible by r, h-C = t-R ≥ 0 and C + b(h-C) = N-1.

Step 2 supplies X = K^s F^N for any sufficiently large s congruent to -l t modulo r. It also gives Y = K^h P^C. For i > 0,

    Y^i = K^(C + i(t-R)) P^C.

Hence X Y^b = K^s F P^C. For each earlier run i = bₖ < b, X Y^i has K^s followed by N-i(t-R) wrappers. This count also holds for i = 0, when the block is X. All those wrappers disappear against the next K^s. The result is

    W(X,Y) = K^(m s - r N + l(t-R)) F P^C.

The prefix length is divisible by r because s + l(t-R) is, and it can be made arbitrarily large. Remove all but v copies by step 1, appending C-c copies of T. This proves the claim.

Taking F = L(U) and instead appending C+1+d copies of T proves that for any available U we can also make K^v U T^d. In particular we can append T.

## 4. Append P and K

First we obtain U P^e for any available U and any e ≥ 0. Choose a sufficiently large available multiple t of r with E = bt ≥ e. Choose an available multiple k of r larger than every bᵢ t and large enough that m k - l t > E. In W(T^k,P^t) the P's at each internal boundary remove the same number of T's. This gives Y = T^d P^E with d = m k - l t > E. Both d and E are divisible by r.

Write j = d-E and c = E+(b-1)j. By step 3 take X = K^v L⟨j⟩(U) P^c with v a large multiple of r. Since Y^i = T^(E+i j) P^E for i > 0, the last X Y^b yields K^v U P^E. For i < b the block X Y^i has 1+c-i j wrappers after its K's, including when i = 0. Hence

    W(X,Y) = K^(m v - r(1+c) + l j) U P^E.

The exponent is a positive multiple of r for large v. Remove the prefix and trim E-e surplus P's by step 1.

Next take Y to be an available positive power of W(T,K) with exponent divisible by r. Its word has length D divisible by r, starts with T, ends with K and has no other letters. With v a sufficiently large multiple of r use

    X = K^v L(U) P^((b-1)D).

For i < b, X Y^i leaves 1+(b-1-i)D wrappers after the K's. The final X Y^b yields K^v L(U) Y. Thus

    W(X,Y) = K^(m v - r(1+(b-1)D) + l D) L(U) Y.

Again step 1 removes the prefix. The first T of Y exposes U. We have obtained U Z where Z is Y without its first letter. To append just K, first append D-2 copies of P and then append Z. The P's consume every letter of Z except its last K.

## 5. Select two actions

Let α ≥ 1 be the length of the initial run of p's. We first construct T^k g for k = m α. In W(T^m,L⟨j⟩(g)) take j > m². Every q wrapper survives since all p's together contribute just m² copies of T. The initial T^k is followed by n wrappers of known positive depths. Append n-1 copies of K to leave just the first wrapper. Append T as many times as its remaining depth to expose g.

Set c = r-1 and v = (α-1)r. Step 3 now gives the following two words, the second by wrapping the representative obtained from step 3 with U acting as T^k g and d = 0.

    F = L⟨k-c⟩(f) P^c,      G = L(K^v T^k g).

Here k > c, and F consists of exactly r wrappers. In W(F,G) append (m-α)r + n-1 copies of K to leave the prefix F^α G. Now append T. The resulting word reduces as follows.

    F^α G T = F^α K^v T^k g = F T^k g = f g.

Indeed the v copies of K remove the last α-1 copies of F. The remaining c copies of P each consume a T. This leaves k-c copies of T to expose f.

This supplies H. The input gives the other applied test and all three syntax conditions of [C003](2026-12-13-two-open.md), so it is complete. The test only requires comparing finite run lengths. It gives no rejection when an earlier run ties or exceeds the last.
