# Proof

**Statement.** For $n\ge1$, $S(n)=\sum_{j=-n}^{n}\binom{2n}{n+j}^2 j\,(H(n+j)-H(n-j))=\binom{4n-1}{2n}$.

Write $C_k=\binom{2n}{k}$ and $A=\binom{4n-1}{2n}=\binom{4n-1}{2n-1}$.

**Step 1 (fold the sum).** Put $k=n+j$, $0\le k\le 2n$:
$S=\sum_k C_k^2(k-n)H(k)-\sum_k C_k^2(k-n)H(2n-k)$.
In the first sum replace $k$ by $2n-k$ (allowed since $C_{2n-k}=C_k$); it becomes $\sum_k C_k^2(n-k)H(2n-k)$. So
$$S=2\sum_{k=0}^{2n}(n-k)C_k^2\,H(2n-k).$$
The same substitution shows $\sum_k (n-k)C_k^2=0$ (it equals its own negative), so we may subtract $H(2n)$ for free:
$$S=-2\sum_{k=0}^{2n}(n-k)C_k\cdot C_k\big(H(2n)-H(2n-k)\big).$$

**Step 2 (a derivative).** For $0\le k\le 2n$, $p_k(x)=\binom{x}{k}=\frac{x(x-1)\cdots(x-k+1)}{k!}$ is a polynomial. By the product rule (logarithmic derivative), at $x=2n$, where no factor vanishes,
$$p_k'(2n)=p_k(2n)\sum_{i=0}^{k-1}\frac1{2n-i}=C_k\big(H(2n)-H(2n-k)\big).$$
Hence $S=-2T$ with $T=\sum_{k=0}^{2n}(n-k)C_k\,p_k'(2n)$.

**Step 3 (split the weight).** For $0\le k\le 2n-1$: $(2n-k)\binom{2n}{k}=2n\binom{2n-1}{k}=2n\binom{2n-1}{2n-1-k}$; for $k=2n$ both sides are $0$ (with $\binom{2n-1}{-1}=0$). So
$$(n-k)C_k=(2n-k)C_k-nC_k=2n\binom{2n-1}{2n-1-k}-n\binom{2n}{2n-k}.$$

**Step 4 (Vandermonde for polynomial $x$).** For integers $y,m\ge0$, $\sum_{k=0}^{m}\binom{x}{k}\binom{y}{m-k}=\binom{x+y}{m}$ holds for every integer $x\ge0$ (choose $m$ people from $x$ men and $y$ women), and both sides are polynomials in $x$ of degree $\le m$, so it holds for all real $x$. With Step 3 (terms with $k>2n-1$ in the first sum vanish):
$$F(x):=\sum_{k=0}^{2n}(n-k)C_k\binom{x}{k}=2n\binom{x+2n-1}{2n-1}-n\binom{x+2n}{2n}.$$

**Step 5 (differentiate at $x=2n$).** $T=F'(2n)$. Now $\binom{x+2n-1}{2n-1}=\frac{(x+1)\cdots(x+2n-1)}{(2n-1)!}$, whose derivative at $x=2n$ is $A\sum_{i=1}^{2n-1}\frac1{2n+i}=A\,(H(4n-1)-H(2n))$. Likewise the derivative of $\binom{x+2n}{2n}$ at $2n$ is $\binom{4n}{2n}(H(4n)-H(2n))=2A\,(H(4n)-H(2n))$, using $\binom{4n}{2n}=\frac{4n}{2n}\binom{4n-1}{2n-1}=2A$. Therefore
$$T=2nA\big(H(4n-1)-H(2n)\big)-2nA\big(H(4n)-H(2n)\big)=-2nA\cdot\frac1{4n}=-\frac A2.$$

**Conclusion.** $S=-2T=A=\binom{4n-1}{2n}$. $\blacksquare$

**Checks.** `check_identity.py` verifies with exact fractions, for $1\le n\le 40$: the identity itself, Step 1, Step 3, and $T=-A/2$; and Step 4 at non-integer rational $x$ for $n\le7$. (Evidence only; the proof above is general.)
