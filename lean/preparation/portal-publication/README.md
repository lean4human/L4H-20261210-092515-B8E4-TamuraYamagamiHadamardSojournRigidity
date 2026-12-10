# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Tamura–Yamagami Hadamard sojourn rigidity for two-state unitary coins

## Original statement

    Consider the two-state discrete-time quantum walk on $\mathbb Z$ starting at the origin, with the left and right directions as the fixed coin basis. Let $U$ be a complex $2\times2$ unitary coin and $\phi\in\mathbb C^2$ any unit initial vector. Put $S_L=\Pi_L U$ and $S_R=\Pi_R U$, where $\Pi_L,\Pi_R$ project onto the left and right coordinates.
    
    For a path with successive directions $s_1,\ldots,s_n$, use the operator $S_{s_n}\cdots S_{s_1}$ and write $X_j$ for the position after $j$ steps. Count an interval $[j,j+1)$ as positive when $X_j>0$ or when $X_j=0$ and $X_{j+1}=1$. Let $\Gamma_n(k)$ be the sum of the path operators over paths that return to the origin at step $n$ and have exactly $k$ positive intervals. Write $w_n(k)=\|\Gamma_n(k)\phi\|_2^2$ and $T_m=\sum_{j=0}^{4m} w_{4m}(j)$. The conditional law is exactly uniform at time $4m$ if $T_m>0$ and $w_{4m}(k)/T_m$ is $1/(2m-1)$ for $k=2,4,\ldots,4m-2$ and zero for all other nonnegative $k$.
    
    Are the following three conditions equivalent for every such pair $(U,\phi)$?
    
    1. The conditional law is exactly uniform at time $8$.
    2. Every entry of $U$ in the fixed direction basis has modulus $1/\sqrt{2}$.
    3. The conditional law is exactly uniform at every time $4m$ for integers $m\ge 1$.

## Source or original work

    Shunya Tamura and Tomoki Yamagami, Hadamard Rigidity of Positive Sojourn Time Distributions for Rotation Coins, arXiv:2609.05033v1 (4 September 2026), DOI 10.48550/arXiv.2609.05033. §5, p. 17, the two paragraphs before “Conflict of interest”. The walk and normalization are defined in §2, pp. 3–4.

## Definitions and assumptions

    The coin satisfies $U^\dagger U=I_2$ and the initial vector has $\|\phi\|_2^2=1$. The direction projections are fixed. Exact uniformity includes positivity of the normalizing total at the time in question.
