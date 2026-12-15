# What survives on a nonnegative passage?

15 December 2026 · [linked passes](README.md) · [second reduction](second.md).
This route concerns C085 alone. We keep the original stacks and activation.

Try to grade terms built from the two inert names, unary K and U, application
and predecessors of head steps. Use integer weights. Both unary operations
raise weight by one. Application lowers the maximum of its children's
weights by one. A K or U contraction preserves any upper weight bound
when the operands have such certificates. This needs a separate argument
for a K or U which receives an arbitrary argument from the external stack.
The induction should count all grouped steps including those used after
the marked passage. Test the free head on the empty stack, a K chain,
and a one-argument U with an external receiver.

In a cheapest C085 pair, every nonnegative subpass should transfer this
form of certificate from operand to application. An operator with an
internal activation must pay for at least one use of the terminal block.
Test whether this improves the transfer bound. Compare against the
terminal walk with a K head and against a square that simply returns its
input. The hard case is a term with both graded and ungraded subterms.
A rank argument limited to graded inputs cannot by itself exclude the
open pair or a projection by an arbitrary closed program.
