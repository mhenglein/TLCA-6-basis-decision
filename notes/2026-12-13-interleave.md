# Repeated pairs with an extra final run

13 December 2026. Codex TLCA-6, base f80595f, [issue 12](https://github.com/mhenglein/TLCA-6-basis-decision/issues/12). Ordinary β argument.

## Claim and boundary

Let the input contain I, K and T, with I x = x, K x y = x and T y x = x y. Suppose also that it contains the rule W with

    W p q x = (p · q)^a · q^b acting on x,

where a ≥ 2 and b ≥ 1. The dot denotes composition in the displayed order, so the smallest example is p (q (p (q (q x)))). Then the set is complete. A chain which projects to this word by filling other parameters with I works too. No side branches are included in this projection.

For the input consisting of I,K,T and W alone, the answer changes if b = 0. The whole pair repeats, so [matching blocks](2026-12-13-powers.md) exclude H. If a = 1, b ≥ 1, [two blocks](2026-12-13-word.md) suffice. For a = 1 and b = 0 this four-rule input lacks copying.

## Why a permissive substitution is insufficient

Take a = 2, b = 1. If arbitrary lambda terms are allowed, set D = λu v w.v, p z = z K and q z = λt.t (z D) (f (g z)). Then p (q z) reduces to z D. Applying this pair twice to q x gives q x D D, hence f (g x). But q already uses the composition we need inside its own definition. We must produce actual expressions without assuming this abstraction.

## Route and allowed operations

We will append arbitrary numbers of T, then append K. After this we can remove all but two selected operations from a word. The proof constructs a template using just W, I, K, T and its supplied arguments. W(A,B) means the expression W A B. It implements (A · B)^a · B^b. We suppress dots within words. We never assume concatenation is available.

As in the two-block proof, a word describes action on a fresh argument. Equality means β-conversion after application. It is preserved in longer words by substitution. Whenever an actual input to a constructor is needed we use the expression constructed, without inferring any unapplied β-equality.

Let L(A) be the expression T A, and P = L(I). The rules are

    L(A) K = I,    L(A) T = A,    P K = P T = I.

Use L⟨j⟩(A) for j nested wrappings. A K encountered before j consecutive T's have been consumed discards the remaining wrapper. A superscript on a word always means repetition, so L(A)^j is different. Put r = a-1.

## Step 1. Removing a prefix

If an available U acts as K^r V, then for any d ≥ 0 we can obtain V T^d. Choose u a power of a so large that bu > d. For any X, the action X^u is available by iterating W(X,I). In particular this supplies T^u. With j = bu-d ≥ 1,

    W(L⟨u+j⟩(U),T^u) = L⟨j⟩(U)^a T^(bu) = V T^d.

Indeed, each of the a pairs leaves one j-fold wrapper. The last of these consumes j copies of T to yield U. The other r each encounter a K and disappear. Thus we can remove any positive multiple of r leading K's, appending as many T's as desired at the last removal.

## Step 2. Preparing copies

For any wrapper F = L(A), any power t of a, any multiple s ≥ 0 of r and any d ≥ 0, we can obtain

    K^s F^((b+1)t) T^d.

Build K^q for arbitrarily large q divisible by r. Start at I and iterate W(–,K), changing q to aq + a+b. A multiple of r iterations gives q divisible by r. For q ≥ t,

    W(K^q,F^t) = K^(a q - r t) F^((b+1)t).

At each of the a-1 internal boundaries, t wrappers each cancel one K. Choose q large enough to remove at least r initial K's by step 1, leaving s, and append d copies of T. In particular take F = P and t sufficiently large. Cancelling any surplus copies of P with T produces K^s P^c for every c ≥ 0.

## Step 3. Preparing one wrapper

We now obtain, for every wrapper F, every nonnegative multiple v of r and every c ≥ 0,

    K^v F P^c.

Choose a positive multiple R of r with C = (b+1)R - 1 ≥ c. Choose a power t of a at least R. Set

    N = (b+1)t,     h = t + bR - 1.

Then h is a multiple of r, since t is 1 modulo r. Also h-C = t-R ≥ 0 and h + b(h-C) = N-1. By step 2 choose X = K^s F^N for an arbitrarily large multiple s of r and Y = K^h P^C. We have

    X Y = K^s F^(N-h) P^C,      Y^(b+1) = K^(N-1) P^C.

Thus the last X Y^(b+1) in W(X,Y) yields K^s F P^C. Each preceding X Y has N-h+C wrappers after its K's. They cancel against the next s copies of K, choosing s at least N-h+C. Therefore

    W(X,Y) = K^(a s - r(N-h+C)) F P^C.

This prefix length is a multiple of r, as large as needed. Remove all but v copies by step 1, appending C-c copies of T. This proves the claim. By the same calculation with C+1+d copies of T, taking F = L(A), we can also make K^v A T^d for arbitrary A. In particular we can append T.

## Step 4. Appending K

First we can append any number e of P's to arbitrary A. We can prepare Y = T^d P^e for some d > e. Indeed take a power l of a with (b+1)l ≥ e and a sufficiently large power k of a. The rule W(T^k,P^l) gives T^(ak-rl) P^((b+1)l). Now append T to remove excess P's. This gives the claimed Y with d = ak-rl.

Take j = b(d-e) and F = L⟨j⟩(A). Step 3 supplies X = K^v F P^d for a sufficiently large multiple v of r. Then X Y = K^v F P^e, and Y^(b+1) = T^(d+j) P^e. It follows that

    W(X,Y) = K^(a v - r(1+e)) A P^e.

The first a-1 pairs each lose the final 1+e wrappers against the next K's. The final X Y^(b+1) exposes A. Step 1 removes the prefix.

Next take Y = W(T,K) = (T K)^a K^b. This word consists only of K and T. Write D for its length. Choose X = K^v L(A) P^D using step 3 for a large multiple v of r. Then X Y = K^v L(A), and

    W(X,Y) = K^(a v - r) L(A) Y^b.

The first letter of Y^b is T. Removing the K prefix gives A Z, where Z is Y^b without its first letter. It ends with K. Thus we can append this fixed Z to any action. Append first |Z|-1 copies of P and then Z. Only the final K remains. We can now append K.

## Step 5. Composition

For arbitrary B, use

    W(T,L(B)) = T B^(a-1) L(B)^(b+1).

Append b+1 copies of K. This gives T B^(a-1). Taking B = L(g), append a-2 copies of K and one T to obtain T g. Here T g as a word means the action x ↦ T (g x), with its own constructed representative.

Put F = L(f) and G = L(T g), using that representative. The action W(F,G) consists of 2a+b wrappers beginning F G. Append 2a+b-2 copies of K to leave F G. Append T. The result is F T g = f g, namely x ↦ f (g x).

This supplies H. The input supplies the other applied test and all three syntactic conditions of [C003](2026-12-13-two-open.md). Hence it is complete. The argument makes no assertion about arbitrary unbalanced or interleaved chains.
