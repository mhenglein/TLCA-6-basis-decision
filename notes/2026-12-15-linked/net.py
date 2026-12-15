"""Direct checks of the positive net witnesses. No search for nonexistence."""


def apply(p, *inputs):
    for arg in inputs:
        p = p, arg
    return p


def head(term, limit):
    """Read the head and the entire residual stack, in application order."""
    stack = []
    steps = 0
    while True:
        while isinstance(term, tuple):
            term, arg = term
            stack.append(arg)
        if term == "K" and len(stack) >= 2:
            term = stack.pop()
            stack.pop()
        elif term == "U" and len(stack) >= 3:
            a, b, z = stack.pop(), stack.pop(), stack.pop()
            term = apply(b, (a, z), (z, (z, z)))
        else:
            return term, tuple(reversed(stack)), steps
        steps += 1
        if steps > limit:
            raise RuntimeError("witness exceeded step cap, result unknown")


def controls():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    identity = apply("U", "K", apply("U", "K", ("K", "K")))
    for marker in ("F", "X", "K", "U"):
        assert head((identity, marker), 5) == (marker, (), 5)
    assert head(("K", "F"), 1) == ("K", ("F",), 0)
    assert head(apply("K", "F", "X", "X"), 1) == ("F", ("X",), 1)
    print("identity on four heads, partial K and F with a residual X passed")

    programs = [identity]
    for _ in range(16):
        programs.append(apply("U", programs[-1], identity))
    total = longest = 0
    for m in range(17):
        for n in range(m + 2):
            if n == m + 1:
                program, expected, cost = "K", ("X",) * m, 1
            else:
                d = m - n
                program = programs[d]
                expected = (("F", ("F", "F")),) * d + ("X",) * n
                cost = 5 + 6*d
            result, args, steps = head(apply(program, "F", *(["X"] * n)), 128)
            assert result == "F" and args == expected and len(args) == m
            assert steps == cost
            total += 1
            longest = max(longest, steps)
    print("0 <= m <= 16, 0 <= n <= m+1, full residual stacks matched", total)
    print("maximum grouped steps", longest, "cap", 128)


if __name__ == "__main__":
    controls()
