# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Inclusion of the ZVP and NN cones at every approximation level

## Original statement

    For each product cone $K$ specified below, does
    $$
    \mathcal K_{\mathrm{ZVP},r}(K)\subseteq \mathcal K_{\mathrm{NN},r}(K)
    $$
    hold for every $r\in\mathbb N$?

## Source or original work

    Mitsuhiro Nishijima and Kazuhide Nakata, Generalizations of doubly nonnegative cones and their comparison, arXiv:2204.12119v4. Section 6, page 27, paragraph beginning ‘As noted in Section 1’.

## Definitions and assumptions

    Write $\mathbb N=\{0,1,2,\ldots\}$. Take either of the following cone families, with $p,b,k_h,m_h\in\mathbb N$ and positive total ambient dimension $n$. Here $\mathbb S^m$ is the space of real symmetric matrices, $\mathbb S_+^m$ is its positive semidefinite cone, and $\operatorname{svec}$ lists the upper triangle with off-diagonal entries multiplied by $\sqrt 2$.
    
    $$
    \begin{aligned}
    K&=\mathbb R_+^p\times\prod_{h=1}^b L^{k_h+1},
    &L^{k+1}&=\{(t,z)\in\mathbb R\times\mathbb R^k:t\ge\|z\|_2\},\\
    K&=\mathbb R_+^p\times\prod_{h=1}^b\operatorname{svec}(\mathbb S_+^{m_h}).
    \end{aligned}
    $$
    
    Write $u=(u_1,\ldots,u_p)$ for the orthant coordinates. The ZVP generator list $\phi_1,\ldots,\phi_q$ for the first family, in coordinates $x=(u,(t_h,z_h)_{h=1}^b)$, is
    
    $$
    u_i\ (1\le i\le p),\qquad
    t_h,\quad t_h^2-\|z_h\|_2^2\ (1\le h\le b),\qquad
    \ell(x)=\sum_{i=1}^p u_i+\sum_{h=1}^b t_h .
    $$
    
    For the second family, in coordinates $x=(u,(\operatorname{svec}(X_h))_{h=1}^b)$, the list is
    
    $$
    u_i\ (1\le i\le p),\qquad
    \det X_h[S,S]\ (1\le h\le b,\ S\subseteq\{1,\ldots,m_h\}),\qquad
    \ell(x)=\sum_{i=1}^p u_i+\sum_{h=1}^b\operatorname{tr}(X_h).
    $$
    
    Here $X_h[S,S]$ is the principal submatrix on $S$, with the empty determinant equal to $1$. In both lists the linear polynomial $\ell(x)=e^\top x$ uses the Jordan identity $e$ for the product and is itself among the generators.
    
    Let $H^{n,d}$ be the space of real homogeneous polynomials of degree $d$ in $n$ variables, and let $d_i$ be the degree of $\phi_i$. Generator indices may repeat and the empty product is $1$. Define
    
    $$
    \begin{aligned}
    \mathcal E_m
    &=\operatorname{conv}\left\{
      \psi^2\prod_{j=1}^{k}\phi_{i_j}:
      \begin{array}{l}
        k\in\mathbb N,\quad i_j\in\{1,\ldots,q\},\\
        d\in\mathbb N,\quad 2d+\sum_{j=1}^k d_{i_j}=m,\quad
        \psi\in H^{n,d}
      \end{array}\right\},\\
    \mathcal K_{\mathrm{ZVP},r}(K)
    &=\{A\in\mathbb S^n:\ell(x)^r x^\top Ax\in\mathcal E_{r+2}\}.
    \end{aligned}
    $$
    
    Let $Q(x)=x\circ x$ be the Jordan square. It acts by $u_i\mapsto u_i^2$ on the orthant, $(t_h,z_h)\mapsto(t_h^2+\|z_h\|_2^2,2t_hz_h)$ on a second-order block, and $\operatorname{svec}(X_h)\mapsto\operatorname{svec}(X_h^2)$ on a matrix block. Define
    
    $$
    \begin{aligned}
    \Sigma^{n,2d}&=\operatorname{conv}\{\theta^2:\theta\in H^{n,d}\},\\
    \mathcal K_{\mathrm{NN},r}(K)
    &=\left\{A\in\mathbb S^n:
      (x^\top x)^r Q(x)^\top A Q(x)\in\Sigma^{n,2(r+2)}\right\}.
    \end{aligned}
    $$
