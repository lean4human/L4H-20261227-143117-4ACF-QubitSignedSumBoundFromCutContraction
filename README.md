# Signed-sum bounds from an admissible cut contraction

## Original statement

The inequalities $M^2\ge(1-\rho)Q+\rho\operatorname{tr}(B^2)$ and $M^2\ge((1-\rho)/g+\rho/r)L^2$ hold.

## Source or original work

Ion Nechita and Monique Laurent, December 2026 preprint on the most incompatible dichotomic qubit measurements, arXiv version one.

## Definitions and assumptions

For a family of vectors in $\mathbb R^3$, let $L$ be the sum of their lengths, $Q$ the sum of their squared lengths, and $M$ the largest length of a signed sum. Let $g\ge 2$, $r=\min(3,g)$ and $0\le\rho\le 1$. For every tuple of $g$ unit directions with Gram matrix $U$, assume that $(1-\rho)I+\rho U$ belongs to the cut polytope. For each $x_i$ write $x_i=\ell_i u_i$ with $\ell_i=\|x_i\|$ and $u_i$ a unit vector, and set $B=\sum_i\ell_i u_i u_i^{\mathsf T}$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section 5. Six settings

https://arxiv.org/pdf/2612.36545v1

Paper 6b30dbb602cdd4afa4a51587 / 6 / six-settings

SHA-256: 298681ee2d8578d3ab3060aa4cad138bd71483e73a9fa7c53e6174f128c7d05d

Section 5, Theorem 5.1, equations 5.2–5.3, page 16

Then, every $x\in(\mathbb R^3)^g$ satisfies $M(x)^2\ge(1-\rho)Q(x)+\rho\operatorname{tr}(B^2)$, $M(x)^2\ge\left(\frac{1-\rho}{g}+\frac{\rho}{r}\right)L(x)^2$.
