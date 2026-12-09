# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cameron et al.’s Question 6.1 on fractional zero forcing as a lower bound for maximum nullity

## Original statement

    Does $M(G)\ge Z^*(G)$ hold for every finite simple graph $G$?

## Source or original work

    Thomas R. Cameron, Leslie Hogben, Franklin H. J. Kenter, Seyed Ahmad Mojallal, Houston Schuerger, Forts, (fractional) zero forcing, and Cartesian products of graphs, arXiv:2310.17904v3 (4 February 2026). §6.2, p. 23, Question 6.1, second sentence. The same question occurs in v1 and v2 on p. 19. Mojallal’s Theorem 1.1 gives a counterexample.

## Definitions and assumptions

    The graph $G$ is finite, undirected, and simple. A fort is a nonempty set $F\subseteq V(G)$ such that $|N_G(v)\cap F|\ne 1$ for each $v\notin F$. The fractional zero forcing number $Z^*(G)$ is the minimum of $\sum_{v\in V(G)} w_v$ over nonnegative real vertex weights with $\sum_{v\in F}w_v\ge 1$ for each inclusion-minimal fort $F$. The maximum nullity $M(G)$ is the maximum of $\dim_{\mathbb R}\ker A$ over real symmetric matrices indexed by $V(G)$ with arbitrary diagonal and $A_{uv}\ne 0$ exactly when $uv\in E(G)$ for distinct $u,v$.
