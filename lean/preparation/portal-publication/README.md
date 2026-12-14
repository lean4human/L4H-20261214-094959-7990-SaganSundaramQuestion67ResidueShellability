# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sagan and Sundaram’s Question 6.7 (Second Part) on Shellability

## Original statement

    Let $P_{n,d,r}$ consist of a fresh minimum $\hat 0$ and the ordered set partitions $(B_1,\ldots,B_\ell)$ of $[n]=\{1,\ldots,n\}$ into nonempty blocks with $|B_a|\equiv r\pmod d$ for every $a$. The order on the partitions is inherited from ordered refinement. Thus $\omega\leq\psi$ if $\psi$ is obtained by taking unions of consecutive blocks of $\omega$, in their original order.
    
    Delete $\hat 0$ and, when it exists, the one-block maximum $([n])$. The faces of the resulting order complex are the chains of the remaining poset, including the empty chain. Its facets are the inclusion-maximal chains. A nonpure shelling is an enumeration $F_1,\ldots,F_m$ of all facets without repetition such that for every $i<j$ there are $k<j$ and $v\in F_j$ with
    $$F_i\cap F_j\subseteq F_k\cap F_j=F_j\setminus\{v\}.$$
    
    Is $P_{n,d,r}$ shellable in this sense for every $n,d,r$ in the stated range?

## Source or original work

    Bruce E. Sagan and Sheila Sundaram, Ordered set partition posets, arXiv:2506.23355v3 (4 June 2026). The second question of Question 6.7, at the beginning of printed and PDF page 41. The residue condition, the adjoined bottom, and the example with maximal chains of unequal lengths are in the preceding paragraph on page 40.

## Definitions and assumptions

    The size $n$ is a nonnegative integer and $d,r$ are integers with $1<r<d$, so $r$ is a residue modulo $d$. At size zero the partition set is empty, as in the paper. The one-block maximum exists precisely for positive $n$ with $n\equiv r\pmod d$. For other $n$ the chain complex uses all the genuine partitions. The facets need not have equal sizes.
