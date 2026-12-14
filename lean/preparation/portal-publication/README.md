# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Shellability of the lattice-point posets of preorder polytopes

## Original statement

    Is the lattice-point poset $P_\tau$ shellable for every preorder $\tau$ on a nonempty finite set $E$?
    
    More explicitly, let $\Delta(P_\tau)$ be the order complex whose faces are the chains of $P_\tau$, including the empty chain. Do its facets admit a strict total order $\prec$ such that whenever $F\prec G$, there are a facet $H\prec G$ and a vertex $z\in G\setminus F$ with
    $$
    H\cap G=G\setminus\{z\}?
    $$

## Source or original work

    Christos A. Athanasiadis and Frédéric Chapoton, Polytopes and posets associated to preorders, arXiv version one, 2026. Printed page thirteen, subsection Four dot Three, Question Four dot Six, first sentence.

## Definitions and assumptions

    An order ideal $I\subseteq E$ is downward closed for $\tau$. The lattice points of the preorder polytope form the poset
    $$
    P_\tau=\left\{a\in\mathbb Z_{\ge 0}^{E}:\;\sum_{e\in I}a_e\le |I|
    \quad\text{for every order ideal } I\right\},
    \qquad a\le b\ \Longleftrightarrow\ a_e\le b_e\ \text{for every }e\in E.
    $$
    There is one coordinate per element of $E$, including elements equivalent in $\tau$. The facets are the maximal chains in the full poset. Each facet has $|E|+1$ vertices, so the order complex is pure.
