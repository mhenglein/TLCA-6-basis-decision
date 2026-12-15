# Can the first argument carry the whole program?

15 December 2026 · Codex TLCA-6-first-1215 · [Issue 91](https://github.com/mhenglein/TLCA-6-basis-decision/issues/91) · [Q004](../research/questions/Q004.md) · Base `cbaee138e880ecbe63c4c90d9c0abda73fc0a625` · Exploratory outline

## Exact question

Keep the [closed β convention](../research/problem.md). Fix K and vary U t b x = M through all pure application trees with exactly one b and one x. Can one always decide whether the pair is a basis? The count of t is unbounded. Counts zero and one are affine. Hardness on a subclass with at least two t's would suffice.

## Construction and route

Adapt the [middle-slot reduction](https://github.com/mhenglein/TLCA-6-basis-decision/tree/1b7f567be2a2888453b7895c284a915205bdf98e/notes/2026-12-15-arbitrary). Swapping the arguments puts the tested input at the head on a bare U pass. The previous proof of a literal U then fails. Instead try

    U t b x = b t t V(t,x) B(t) t C(t).

Here [j]v wraps v in j copies of K and τj = [j]K. For a test receiver y that reaches the bare name, U y U d immediately gives a head y with arguments after a second U contraction. This should exclude the wrong receiver even with a suffix. U y τ4 d gives y. Use the old three nested tests with selector τ4 to force k,g,p to K,U,K on a single assignment. Minimize just the selected third-slot walk with empty exit, admitting arbitrary other copies and suffixes. Use confluence to recover the program.

Try k(t) = t t t and g(t) = t τ7 τ6 K K K K K K K with each K built from k(t). Define C(t)=t τ6, B(t)=k(t) (execute(k(t),t)). A successful helper at t sends V(t,h) to h τ18. Supply t and `[2] (U ([2]a))` to U. This produces a record with nine arguments at h. The first argument is τ18. Reading it at τ6 should give a. First use t=K for R(a), then t=R(b) for P(a,b). Reading P at τ8 K should give b. No instruction needs to run while building these records.

For the main call use t=P(P(f,r),[7]U). Test success should give V(t,x) =β `[2] (f (r x))`. Feed τ2 to U as its second input. C(t) and t use up the two wrappers. Use P's last field and composition to obtain exchange. Invoke SingleUniform.two_tests from [C047](../research/claims/C047.md) for closed completeness.

For the program encode SK application a⋆b by U P(U,P(a,b)) τ3 K. This should select an instruction in B. Check reduction on every input by simulation and a strict decrease on observed head paths. Combine both directions with an effective syntax writer and a diagonal argument. Test whether one iterated block suffices.

## Falsification and limits

Check each record equation on fresh, distinct arguments. Check k,g at K, R and a packet. Include constant programs of opposite outputs, divergent machines, and an open input that an invalid receiver would drop. A successful bounded trace proves only that trace. Neither a timeout nor a search bound implies failure. No claim that all first-slot bodies are classified by counts, or that the last case follows.

Use one Lean thread, exact axiom audits, independent computation and review. The first obligation is verifying the record and selector equations before launching a full proof.

## Outcome

The construction worked. See the [checked theorem and reproduction](2026-12-15-first/README.md) and [independent review](../reviews/2026-12-15-first.md). The minimum must include all raw substitutions and incoming stacks, with a common empty exit. The manuscript gives the proof and the precise single-context restriction.
