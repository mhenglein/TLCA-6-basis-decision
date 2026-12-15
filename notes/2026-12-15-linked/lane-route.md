# Can the square hide the argument deeper in the first slot?

15 December 2026 · [one slot](second-square-route.md).

Follow any finite path of head contractions and first slots in U a b.
Start with q = t t. At a first-slot step require a to be live. A
nonnegative gain through b on a q transmits the comparison with
R(q) down that path. In the self-pass exit case choose a shortest
neutral walk into q with the given endpoint. A negative gain through
b would force a maximal pass by the live a, producing a cheaper walk
with that same endpoint. A negative prefix in the terminal case
would also supply a cheaper neutral walk. Test a path ending at t.

A pushed exit instead leaves the activation on q followed by a list.
Here ask that any route above t through the second slot b gains at
most zero, and through a at most one. Keep the actual route for
the induction. At each step its input length is at least the target
length. For steps along a path distinguish a hit at t from the case
where the route continues. Test iterates of U x ((U x) (U x)),
as well as other heads with the same bounds. Avoid assuming any
unproved positional restriction at an arbitrary node.
