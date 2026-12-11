# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Shift collisions of three-term bracket expressions

## Original statement

    Define the bracket sequence, its image, and its collision set by
    
    $$
    w_n=n+a\left\lfloor\frac{n}{a}\right\rfloor+(a+\delta)\left\lfloor\frac{n}{\delta}\right\rfloor,\qquad W=\{w_n:n\ge 0\},\qquad C(k)=\{x\in W:x+k\in W\}.
    $$
    
    For which shifts $k$ is $C(k)$ nonempty, and how many collisions occur in one heap period of length $h=(3\delta+a)a$? Establish the following arithmetic classification and count.
    
    Put $q=a\delta$ and $t=k\bmod h$. For $d>0$, $0\le\ell<q$, and $e\in\{0,1\}$, set
    
    $$
    B_d(\ell,e)=\begin{cases}
    d-(\ell\bmod d),&e=0,\\
    \ell\bmod d,&e=1.
    \end{cases}
    $$
    
    Show that $C(k)$ is nonempty exactly when there are $0\le\ell<q$ and $u,v\in\{0,1\}$ satisfying
    
    $$
    t=w_\ell+au+(a+\delta)v,\qquad B_a(\ell,u)>0,\qquad B_\delta(\ell,v)>0.
    $$
    
    Show also that for every integer $j\ge 0$,
    
    $$
    \left|C(k)\cap[jh,(j+1)h)\right|=
    \sum_{\ell=0}^{q-1}\ \sum_{u=0}^{1}\ \sum_{v=0}^{1}
    \mathbf{1}_{\{t=w_\ell+au+(a+\delta)v\}}\,
    B_a(\ell,u)B_\delta(\ell,v).
    $$
    
    Here $\mathbf{1}_{\{P\}}$ equals one when $P$ holds and zero otherwise. Each element of the collision set is counted once.

## Source or original work

    Urban Larsson and Hikaru Manabe, Additive Subtraction Games. The setup appears in Section Seven, Question Twenty, on page eighteen. The first part of the question is on page nineteen of version two.

## Definitions and assumptions

    Let $a$ and $\delta$ be positive integers with $\gcd(a,\delta)=1$. Let $k$ be any positive integer. The sequence indices and heap sizes are nonnegative integers.
