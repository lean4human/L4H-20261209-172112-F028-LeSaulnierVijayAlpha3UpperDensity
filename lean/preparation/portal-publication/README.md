# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    LeSaulnier–Vijay conjecture on the supremum of upper densities of 3-free sets

## Original statement

    Call a set $S\subseteq\mathbb{Z}_{>0}$ **3-free** if it admits a listing $(a_i)$ of all its elements, each occurring exactly once, such that there are no indices $i<j<k$ with $a_i+a_k=2a_j$. Let
    $$
    \overline{d}(S)=\limsup_{n\to\infty}\frac{\lvert S\cap\{1,\ldots,n\}\rvert}{n},
    $$
    
    $$
    \alpha(3)=\sup\bigl\{\overline{d}(S)\mid S\subseteq\mathbb{Z}_{>0},\ S\text{ is 3-free}\bigr\}.
    $$
    LeSaulnier and Vijay conjecture that
    $$
    \alpha(3)=\frac{1}{2}.
    $$

## Source or original work

    Timothy D. LeSaulnier and Sujith Vijay, On Permutations Avoiding Arithmetic Progressions, arXiv:1004.1740v1, 10 April 2010. Printed p. 4, final paragraph before References, the $\alpha(3)=1/2$ clause. See p. 3 for the definitions.

## Definitions and assumptions

    For finite $S$ the listing is finite. For infinite $S$ it is indexed by the natural numbers. The indices in a forbidden subsequence may have gaps, and both signs of the common difference count. The density uses positive integer cutoffs $n$.
