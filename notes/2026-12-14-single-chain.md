# Unequal factors with a common weight

Use K and U a b z = b (a z) R[z] under [closed β](../research/problem.md). Keep the notation [d]x, W and T_A of the [leaf test](2026-12-14-single-parity.md). Suppose R is the right-nested application

    S₁ (S₂ (… (Sₕ z)…)).

All factors Sᵢ are nonleaf trees on z. Define w(z) = 4 and w(z B₁ … Bᵣ) = 4+r+w(B₁) for r ≥ 1.

**Theorem.** When all factors have the same weight w and h ≥ 5, the pair is a basis. In particular this improves the [trailing square-chain bound](2026-12-14-single-cascade.md) from seven to five. It makes no minimality claim and does not change the inner-chain bound.

Put A = [w]K, L = T_A(K), and t(y) = W(L,U y). Direct expansion gives

    t(y) z = z A R[K] R[R[z]] (y R[z]) R[R[z]].

Fix t = t(y). For any S, S[t] A reduces up to β conversion to A with w(S)+1 operands. For nonleaf S, S[t] itself gives A with w(S) operands. Prove these facts together. At the leaf use the five-operand formula on A. In z B₁ … Bᵣ, use it on B₁[t], then the first fact for B₁ and the remaining r−1 operands. Thus each Sᵢ[t] gives K and R[t] gives [h]t. The selected leaf of S has depth of parity w(S), since the path to B₁ uses r edges. Consecutive factors occur at opposite depth parities in R, so one of their selected leaves has odd depth in R. See [SingleFactor](../formal/FrontierResearch/SingleFactor.lean).

Let V = W(K,K K) and start with Q = W(U,W(U L,V)). Replace Q by W(K,Q) exactly h−1 times and call the result Q*. Expanding the h+1 calls around V supplies V with t(y) for y = [h−1]x, then h+1 further operands. Since V t = K R[t] = [h+1]t, these operands give Q* x = t. Now

    W(Q*,U ([4]K)) x = t ([3]K) R[R[x]]
                       = y R[[3]K] R[R[x]]
                       = [h−3]x.

Indeed [3]K skips the first three operands in the display for t, then K selects the fourth. The depth h−3 and odd leaf now imply completeness by the leaf test. See [SingleChain](../formal/FrontierResearch/SingleChain.lean).

Run `python3.12 -B notes/2026-12-14-single-parity.py`. Its [closed controls](../results/single-parity.txt) check heights five through ten with Sᵢ = z z, then eight examples with alternating distinct factors. The initial depth and final depth two are checked by actual contractions with distinct inert names. No E₃ primitive is used for these runs. The [reuse argument](2026-12-14-single-reuse.md) settles the shorter chains. Every positive height works.
