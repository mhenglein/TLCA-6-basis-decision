# Is the unary result independent of the input?

15 December 2026 · [first comparison](comparison.md) · [composition](peak-route.md).

An input v reached with gain one sometimes continues with a second
gain-one certificate to x. If R(v) cannot itself pass a certified
input maximally, test whether the first operator has to act as K
or U on **every** input. In particular, after v reduces to K x or
U x with x live, R(v) reduces to x or to U x (v v). A pass of
gain one from either of these heads on a certified input should
require a cheaper encounter. In the U case check both the first
slot and terminal routes.

Induct on the first pass cost. At a full U node both components
are maximal. Recurse on the first component to show its output is
unary. The preceding test then allows recursion on the receiver.
If the receiver is U, its first operand R(v) must itself pass an
input maximally. Show the input has a certificate by joining the
two previous ones with an operand pushed. Keep all costs and lists.
A receiver acting as K can be eliminated on both the original and
arbitrary inputs. Watch for cases in which only the current head,
rather than a uniform behaviour on arbitrary operands, is proved.

Apply the result to the square's maximal slot in the defect case.
Try to pin down the second input received by b. Do not assume that
a nonnegative pass of gain zero has the same rigidity. Test this
boundary using the previous live neutral examples.
