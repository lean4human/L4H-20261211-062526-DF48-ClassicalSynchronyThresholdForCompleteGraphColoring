# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Exact threshold for classical synchronous optimality in complete graph coloring

## Original statement

    Determine the exact diagonal probability at which a synchronous classical strategy first becomes optimal.
    
    For each allowed pair of sizes, put
    $$
    q=\left\lfloor\frac{n}{m}\right\rfloor,\qquad
    r=n\bmod m,\qquad
    B=mq^2+(2q+1)r,\qquad
    d=m-2.
    $$
    
    Define the proposed threshold by
    $$
    a_0=2n-d,\qquad
    D=a_0^2-4d(B-n),\qquad
    k=
    \begin{cases}
    0 & d=0,\\
    \left\lfloor\dfrac{a_0-\lfloor\sqrt D\rfloor+2d-1}{2d}\right\rfloor & d>0.
    \end{cases}
    $$
    $$
    T=B-n-dk(k-1),\qquad
    p_{\mathrm{crit}}(n,m)=\frac{T}{(n-1)(n-dk)+T}.
    $$
    
    Prove that for every real $p\in[0,1]$ there exists a synchronous classical strategy that is optimal among all classical strategies if and only if $p\ge p_{\mathrm{crit}}(n,m)$. In particular, at $p=p_{\mathrm{crit}}(n,m)$ a synchronous strategy attains the classical optimum.

## Source or original work

    Will Bolduc and Michael Jennings, Quantum Coloring Games on Complete Graphs. Section Five, subsection One, the second sentence of the first paragraph, specifically the classical part of the question about the threshold for synchronous optimality, printed page twenty-eight.

## Definitions and assumptions

    Let $n,m$ be natural numbers with $2\le m<n$, and let $p\in[0,1]$. Write $[j]=\{0,\ldots,j-1\}$ for $j=n,m$. Alice and Bob receive an ordered pair $(x,y)\in[n]\times[n]$. Each diagonal pair has probability $p/n$, and each off-diagonal pair has probability $(1-p)/(n(n-1))$. With outputs $a,b\in[m]$, they win exactly when $(x=y)\iff(a=b)$.
    
    A deterministic classical strategy is a pair of local response tables $A,C:[n]\to[m]$, with outputs $A(x)$ and $C(y)$. An arbitrary classical strategy is a probability distribution on such pairs, sampled independently of the referee's input. Its winning probability is the distribution-weighted average of the deterministic winning probabilities. The strategy is synchronous if each table pair with positive probability satisfies $A(x)=C(x)$ for every $x\in[n]$. An optimal strategy attains the largest winning probability among all classical strategies.
