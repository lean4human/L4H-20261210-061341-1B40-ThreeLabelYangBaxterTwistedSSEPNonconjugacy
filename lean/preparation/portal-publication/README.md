# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Nonconjugacy of the three-label Yang–Baxter model to twisted SSEP for rings of length at least four

## Original statement

    Prove that for every $L\ge 4$ and every $f\in\operatorname{Sym}(X)$, the Markov matrices $M_{\check r}$ and $M_f$ are not similar. Equivalently, no invertible real matrix $S$ indexed by the configurations satisfies
    $$
    S M_{\check r}=M_f S.
    $$

## Source or original work

    Mathieu Dabrowski, Loïc Poulain d’Andecy and Eric Ragoucy, Twisted symmetric exclusion processes and set-theoretical R-matrices, arXiv:2602.18204v2 (11 June 2026). J. Phys. A: Math. Theor. 59, 245203 (2026), DOI 10.1088/1751-8121/ae751a. §6.2, Remark 6.3, printed and PDF p. 22. The last sentence announces the result for $L>2$. The preceding calculation proves the case $L=3$, leaving $L\ge 4$ to this problem.

## Definitions and assumptions

    Let $L\ge 4$ be an integer. Take a periodic ring with sites $1,\ldots,L$, label set $X=\{0,1,2\}$ and configuration space $C=X^L$. The bond with left site $i$ is the ordered pair of sites $(i,i+1)$ for $i<L$, and the final bond is $(L,1)$.
    
    For the model in equation (6.12), let $s=(0\;2)$ be the transposition of $0$ and $2$. Set $\sigma_0=\sigma_2=s$ and $\sigma_1=\mathrm{id}_X$. On every bond, including $(L,1)$, replace the ordered labels $(a,b)$ by
    $$
    \check r(a,b)=(\sigma_a(b),\sigma_b(a)).
    $$
    For the twisted symmetric simple exclusion process, choose any permutation $f\in\operatorname{Sym}(X)$. On bonds $(i,i+1)$ with $i<L$, replace $(a,b)$ by $(b,a)$. On $(L,1)$, replace $(a,b)$ by $(f(b),f^{-1}(a))$. In both models a bond update changes only the two entries on that bond.
    
    For either model, let $U_i$ be the update on bond $i$. Its real Markov matrix $M$, with row $y$ and column $x$ indexed by configurations, is
    $$
    M_{y,x}=\sum_{i=1}^L\bigl(\mathbf{1}_{U_i(x)=y}-\mathbf{1}_{x=y}\bigr).
    $$
    Each bond thus contributes its own unit-rate term. Denote the two matrices by $M_{\check r}$ and $M_f$, respectively.
