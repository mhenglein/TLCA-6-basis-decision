"""E002. Check the local actions in the longest-final-run construction."""

from itertools import product
import json

from word import F, G, I, K, T, reduce_word, wrap

pop = wrap(I)


def pattern(runs, x, y):
    return reduce_word(sum((x + y * size for size in runs), ()))


def check_runs(runs):
    m, b, n = len(runs), runs[-1], sum(runs)
    r, earlier = m - 1, n - b
    alpha = next(i + 1 for i, size in enumerate(runs) if size)

    def check(stage, actual, expected):
        if actual != expected:
            raise ValueError(f"wrong action for {runs} at {stage}")

    def w(x, y):
        return pattern(runs, x, y)

    # Check displayed word equalities on their stated inputs, without expanding
    # the nested templates used to supply those inputs.
    for d in (0, 1, 3):
        u = 1
        while u <= d:
            u *= m
        x = wrap(K * r + F, b * u - d)
        check("remove prefix", w(x, T * u), F + T * d)

    for t in (1, m, r):
        q = r * (b * t + 1)
        check("repeat wrappers", w(K * q, wrap(G) * t),
              K * (m * q - earlier * t) + wrap(G) * (b * t))

    # Choose R = r and t = m in step 3.
    c, count, h = b * r - 1, b * m, m + (b - 1) * r - 1
    s = count + 1 + ((-earlier * m - count - 1) % r)
    x, y = K * s + wrap(F) * count, K * h + pop * c
    leading = m * s - r * count + earlier * (m - r)
    check("one wrapper", w(x, y), K * leading + wrap(F) + pop * c)
    check("first congruence", leading % r, 0)

    e, j = b * r, r
    c = e + (b - 1) * j
    v = r * (c + 2)
    x, y = K * v + wrap(F, j) + pop * c, T * (e + j) + pop * e
    leading = m * v - r * (1 + c) + earlier * j
    check("append P", w(x, y), K * leading + F + pop * e)
    check("second congruence", leading % r, 0)

    y = w(T, K) * r
    length = len(y)
    v = r * (2 + (b - 1) * length)
    x = K * v + wrap(F) + pop * ((b - 1) * length)
    leading = m * v - r * (1 + (b - 1) * length) + earlier * length
    check("fixed suffix", w(x, y), K * leading + F + y[1:])
    check("third congruence", leading % r, 0)
    check("append K", reduce_word(F + pop * (length - 2) + y[1:]), F + K)

    k, j = m * alpha, m * m + 1
    letters = "".join("p" + "q" * size for size in runs)
    after_first_q = len(letters[alpha + 1:].split("q")[0])
    tg = w(T * m, wrap(G, j)) + K * (n - 1) + T * (j - m * after_first_q)
    check("prepend flips", reduce_word(tg), T * k + G)
    c, v = r - 1, (alpha - 1) * r
    x, y = wrap(F, k - c) + pop * c, wrap(K * v + T * k + G)
    check("composition", reduce_word(w(x, y) + K * ((m - alpha) * r + n - 1) + T),
          ("f", "g"))


if __name__ == "__main__":
    count = 0
    for m in range(2, 6):
        for b in range(1, 4):
            for earlier in product(range(b), repeat=m - 1):
                check_runs(earlier + (b,))
                count += 1
    if count != 154 or pattern((1, 1), wrap(K + F), T) == F:
        raise ValueError("coverage or equal-run control failed")
    print(json.dumps({"status": "PASS", "summary": "Local word identities and equal-run control",
                      "patterns": count}))
