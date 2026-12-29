# A finite error bound for distinct covering moduli

Suppose $1\le N$, $1\le B$ are integers and $S$ is any subset of the integers in $[N,BN]$. For each $n\in S$ choose a residue $a_n$ modulo $n$. Write $\delta$ for the density of integers outside all these classes and put

$$
\alpha(S)=\prod_{n\in S}(1-1/n).
$$

[The comparison theorem](Cover/Sharp.lean#L92) holds for every positive integer $R$. Set $K=2R^2+2$ and $L=(K!)^{2K}$. Whenever $N>L$, every choice of residues satisfies

$$
\delta \ \ge\ \alpha(S)-\frac{B+4B^2}{R}-\frac{BL}{N}.
$$

Some choice has $\delta\le\alpha(S)$. For fixed $B$ the two errors can be made arbitrarily small, uniformly in $S$, by taking $R$ large first and then $N$ large. The size threshold here grows quickly. The point of this argument is that only finite averages are needed for the bounds.

## 1. An exact replacement rule

Take the mean $E$ over a whole positive common period $M$ of the moduli. Splitting a prefix of length $j$ into full periods and a remainder bounds the difference between its proportion and the mean by $M/j$. Thus the mean of the uncovered indicator is $\delta$. [Period.lean](Cover/Period.lean) also shows that the residues can be chosen one at a time to leave at most $\alpha(S)$ uncovered. Averaging over the $n$ choices at each step multiplies the current uncovered fraction by $1-1/n$, so one of the choices does at least as well.

Let $H_n(x)$ indicate the chosen congruence. Put $q_n=\gcd(n,L)$, $t_n=n/q_n$ and define

$$
W_n(x)=\frac{q_n}{n}\,\mathbf 1_{x\equiv a_n\bmod q_n}.
$$

Then $EW_n=1/n$, and $0\le W_n\le L/N$. For any $M$-periodic weight $X$ with an additional period $D$ such that $\gcd(n,D)=q_n$,

$$
E[XH_n]=E[XW_n].
$$

Indeed, as a function of the residue $j$ modulo $n$, the weighted mass of its class has periods $n$ and $D$, the second by translation in the average. The Chinese remainder theorem makes this mass constant on each class modulo $q_n$. Summing over the $n/q_n$ classes congruent to $a_n$ gives the identity. See [Mean.lean](Cover/Mean.lean).

We will also use

$$
E[W_n H_m]\le \frac{\gcd(q_n,m)}{nm}.
$$

To see this, the two congruences cut out at most one class modulo $\mathrm{lcm}(q_n,m)$. [Weight.lean](Cover/Weight.lean) obtains the same bound by applying the replacement rule to the class modulo $q_n$ with weight $H_m$.

## 2. Paying only for dependent pairs

In the mean of the product of all $1-H_n$, replace them successively by $1-W_n$. Bound the possible increase at each step.

If $\gcd(t_n,L)>1$, charge at most $1/n$, since the other factors lie in $[0,1]$ and $EH_n=1/n$.

Otherwise drop temporarily those remaining factors $1-H_m$ with $\gcd(t_n,m)>1$. The product of the other factors is periodic with period $D$ equal to $L$ times the product of the remaining undropped moduli. Here $\gcd(n,D)=q_n$, so exchanging the factor for $n$ would cost nothing with the temporary omissions.

More explicitly, let $Y$ be the product of the undropped factors other than the factor for $n$, and $P$ the product of those temporarily dropped. Then

$$
E[YP(H_n-W_n)]
\le E[Y(H_n-W_n)]+E[W_n(1-P)]
\le \sum_{\text{dropped }m} E[W_n H_m].
$$

The first term on the right is zero by the replacement rule. This is [one_exchange](Cover/Exchange.lean#L52). The induction in [finite_sieve](Cover/Exchange.lean#L157) leaves every factor present after each step.

## 3. Bounding the two charges

**The first charge.** If a prime $p$ divides both $t_n$ and $L$, then $p\le K$. Moreover $p^{2K}$ divides $L$ and must divide $q_n$, since $t_n$ and $L/q_n$ are coprime. Thus $n$ is divisible by $b^2$ for some $b>K$, namely $b=p^K$. Counting multiples of each $b^2$ and charging $1/N$ each gives a total of at most

$$
B\sum_{b>K} b^{-2}\le B/K.
$$

**The second charge.** Here any prime $p$ common to $t_n$ and $m$ exceeds $K$. Put $d=\gcd(q_n,m)$, a divisor of $L$. Both $n$ and $m$ are multiples of $pd$, and this ordered pair costs at most $d/N^2$. Counting all such pairs, even with multiplicity, gives at most

$$
\sum_{p>K}\sum_{d\mid L} \frac{d}{N^2}\left(\frac{BN}{pd}\right)^2
\le \frac{B^2}{K}\sum_{d\mid L}\frac1d .
$$

Both sums over large indices can stop at $BN$ and include composite indices. The elementary bound on the reciprocal-square tail follows by telescoping $1/(j-1)-1/j$. See [Witness.lean](Cover/Witness.lean), [Charge.lean](Cover/Charge.lean) and [Total.lean](Cover/Total.lean).

To bound the last sum, allow first just the prime 2, giving at most 2. On admitting an odd prime $p$, the reciprocal sum grows by a factor of at most $p/(p-1)$. Indeed division by $p$ injects the new divisors back into the enlarged set. Squaring the factor gives at most $p/(p-2)$. Including every odd integer from 3 to $K-1$ now telescopes. Hence

$$
\left(\sum_{d\mid L}1/d\right)^2\le 4(K-1)\le 16R^2 .
$$

[Small.lean](Cover/Small.lean) performs this induction in steps of two. Since $K\ge R^2$, the two charges together are at most $(B+4B^2)/R$.

## 4. From the weights to independent choices

Write $Z=\sum W_n$, $H=EZ=\sum 1/n\le B$ and $u=L/N$. Pointwise $0\le W_n\le u<1$. On this interval

$$
e^{-w}\le 1-w+w^2\le 1-w+uw.
$$

The first inequality follows from $(1-w+w^2)(1+w)=1+w^3$ and $1+w\le e^w$. Comparing products one factor at a time therefore gives $e^{-Z}\le \prod(1-W_n)+uZ$. Also $e^{-Z}\ge e^{-H}(1+H-Z)$. Taking means,

$$
E\prod(1-W_n)\ge e^{-H}-uH\ge\alpha(S)-uB.
$$

Combining this with the two charges proves the comparison. On $N<n\le BN$ the product $\alpha$ telescopes to $1/B$, yielding [the sharp limiting result](Cover/Interval.lean).

## 5. The original quantifiers

For the inclusive interval in Erdős 27, [Main.lean](Cover/Main.lean#L83) takes a direct route. Since $q_n$ is a proper divisor of $n$, $W_n\le1/2$. Now $e^{-2w}\le1-w$ on $[0,1/2]$, so the same tangent-line argument gives $E\prod(1-W_n)\ge e^{-2B}$. Choose $R$ so the two charges sum to less than $e^{-2B}/2$. For every $N>L$ the uncovered density is at least $e^{-2B}/2$.

Given any proposed real width $C>1$, take an integer $B>C$ and $\varepsilon=e^{-2B}/4$. No system in the smaller interval at such an $N$ can have uncovered density at most $\varepsilon$.
