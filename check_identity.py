from fractions import Fraction as F
from math import comb

def H(m):
    return sum((F(1, i) for i in range(1, m + 1)), F(0))

def dbinom(x, k):
    # derivative of C(x,k) (polynomial in x) at integer x>=k: C(x,k)(H(x)-H(x-k))
    return comb(x, k) * (H(x) - H(x - k))

ok = True
for n in range(1, 41):
    S = sum(comb(2*n, n+j)**2 * j * (H(n+j) - H(n-j)) for j in range(-n, n+1))
    A = comb(4*n-1, 2*n)
    # step 1: S = 2 sum (n-k) C^2 H(2n-k)
    S1 = 2 * sum((n-k) * comb(2*n, k)**2 * H(2*n-k) for k in range(2*n+1))
    # step 2: T = sum (n-k) C(2n,k) dC(x,k)|_{x=2n} = -A/2
    T = sum((n-k) * comb(2*n, k) * dbinom(2*n, k) for k in range(2*n+1))
    # step 3: weight split (n-k)C(2n,k) = 2n C(2n-1,2n-1-k) - n C(2n,2n-k)
    split = all((n-k)*comb(2*n, k) == 2*n*(comb(2*n-1, 2*n-1-k) if k <= 2*n-1 else 0) - n*comb(2*n, 2*n-k) for k in range(2*n+1))
    good = (S == A) and (S1 == S) and (T == F(-A, 2)) and split
    if not good:
        ok = False
        print("FAIL", n, S, A, S1, T)
    if n <= 4:
        print(n, S, A)
# Vandermonde with polynomial x: check at non-integer rational points via generalized binomial
def gbin(x, k):
    r = F(1)
    for i in range(k):
        r = r * (x - i) / (i + 1)
    return r
for n in range(1, 8):
    for x in [F(1, 3), F(-7, 2), F(5, 7)]:
        lhs = sum(gbin(x, k) * (n-k) * comb(2*n, k) for k in range(2*n+1))
        rhs = 2*n*gbin(x+2*n-1, 2*n-1) - n*gbin(x+2*n, 2*n)
        if lhs != rhs:
            ok = False
            print("VFAIL", n, x)
print("all ok" if ok else "FAILURES")
