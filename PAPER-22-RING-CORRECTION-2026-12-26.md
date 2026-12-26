# Paper 22 · correction to Theorem A(1), 26 December 2026 (UTC)

The introductory statement of [Theorem A(1)](https://github.com/eidetic-arithmetic/eidetic-langlands/blob/312fd7db07db4977702e86cfe4ddaf81dbc303bc/papers/paper-22/Tame-GL2-Categorical-Equivalence-and-Local-Detection.tex#L89-L96) incorrectly inverts the Frobenius trace coordinate in its **global ordered-torus target**. The proof in [§2, lines 159–167](https://github.com/eidetic-arithmetic/eidetic-langlands/blob/312fd7db07db4977702e86cfe4ddaf81dbc303bc/papers/paper-22/Tame-GL2-Categorical-Equivalence-and-Local-Detection.tex#L159-L167) uses the intended ring.

With the notation of the article, let $C=k[d]/(d^m-1)$ and $B=C[x,x^{-1}]$. In A(1), replace the displayed definition of $A$ by

$$ A=C[x,z,(x^2-z^2)^{-1},y]/(y^m). $$

Keep $B$ in the kernel $BN$. The earlier definition in A(1) was $A[1/x]$, not $A$.

**Why this matters.** On the ordered-torus family $S=I$, $\Phi=\operatorname{diag}(x+1,x-1)$ the determinant is $x^2-1$. This family lies in the stated parameter component on $\operatorname{Spec} k[x,(x^2-1)^{-1}]$, including $x=0$. A regular first diagonal entry on this family cannot equal $1/x$ on the dense open $x\ne0$: clearing denominators would yield $x^b(xf-(x^2-1)^a)=0$ in $k[x]$, with $a,b\ge0$, which after cancellation and evaluation at zero is impossible. Thus the target printed in the introduction is not the global target of the restriction map.

On the kernel, however, $uN=0$ and $x^2-u$ is a unit, so $x\cdot(x/(x^2-u))N=N$. At an invertible scalar Frobenius the two target rings also agree locally. This corrects the introductory global restatement; it does not constitute an independent verification of the other algebraic or geometric assertions or of the all-degree analytic equivalence.

[Lean algebra check](lean/TorusRestriction.lean): the two isolated polynomial/module implications were reported replayed with Lean and leanchecker 4.36.0 in the 26 December review. The supplied file is the exact check source, not a formalization of the categorical theorem. The original TeX, PDF and earlier public commit are preserved. For the intended ring consult §2 and the companion torus manuscript.

Source review: 26 December 2026; research repository checkpoint `1c17c31dc86d8bd8aa60877ddbe7d28ecd139631`. This notice corrects the public statement; no new priority claim is made.
