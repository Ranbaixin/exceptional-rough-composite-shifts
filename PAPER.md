# Exceptional sets for rough composite shifts

OpenAI Codex developed the argument and wrote this manuscript. Ranbaixin maintains the work.

**Abstract.** We bound the number of positive integers $n$ for which no positive shift $k$ makes $n+k$ composite with all prime factors greater than $k^2$. Up to $X$ there are $O_\varepsilon(X^{2195/2496+\varepsilon})$ such integers. In any interval of $X$ consecutive positive integers there are $O_\varepsilon(X^{10765/12096+\varepsilon})$, uniformly in its location. A lower sieve weight with a distinguished prime factor detects composites. We control its short sums on successively smaller neighborhoods of the same exceptional set.

## 1. The question and the two estimates

For $m\ge2$ let $P^-(m)$ be its least prime factor. [Erdős Problem 681](https://www.erdosproblems.com/681) asks whether every sufficiently large positive integer $n$ admits an integer $k\ge1$ for which

$$
n+k\text{ is composite},\qquad P^-(n+k)>k^2.
$$

Let $E$ consist of the positive integers with no such $k$.

**Theorem.** For every $\varepsilon>0$ and integer $X\ge2$,

$$
\begin{aligned}
|E\cap[1,X]|&\ll_\varepsilon X^{2195/2496+\varepsilon},\\
\sup_{a\in\mathbb Z_{\ge0}}|E\cap(a,a+X]|&\ll_\varepsilon X^{10765/12096+\varepsilon}.
\end{aligned}
\tag{1}
$$

Both estimates allow infinitely many sparse exceptions. They leave the finiteness of $E$ open.

A composite $n+1$ already works with $k=1$. Hence every $n\in E$ has $n+1$ prime, giving $|E\cap[1,X]|\le\pi(X+1)$, where $\pi$ counts primes. For $n\ge2$ this same prime supplies a witness for [Problem 680](https://www.erdosproblems.com/680), where primality is allowed and the threshold is $k^2+1$. The $0.57+\varepsilon$ exceptional exponent in [Jarosz, version 3](https://isitsolved.com/journal/2611.00180/erdos-680-and-681-exceptions-to-680-up-to-x-number) concerns Problem 680. For Problem 681 that work gives computations and a heuristic model.

[Chojecki](https://www.erdosproblems.com/forum/thread/681#post-4563) proposed averaging over prime predecessors and using a second moment. For each fixed $K\ge2$, [Yu](https://aixiv.online/abs/2612.00864) studies the relative density $d_K$ of primes $p$ such that $p-1$ has no witness $1\le k\le K$. Yu reports $d_K\le\exp(-K^c)$ for some $c>0$ and large $K$, and gives a [stronger lower bound in a subsequent note](https://aixiv.online/abs/2612.01466). The upper bound already implies $|E\cap[1,X]|=o(\pi(X))$ by bounding the upper limit of the ratio by $d_K$ for each fixed $K$ and then letting $K$ tend to infinity. The header of the Erdős 681 reduction file in [open-math-agents #304286](https://github.com/lefttosolve2/open-math-agents/pull/304286) also states an $o(\pi(X))$ bound for Problem 681. We obtain the power savings in (1) by taking the shift ranges to grow as powers of the interval length.

A related result of [Matomäki, Theorem 1.1](https://arxiv.org/pdf/2012.11565#page=2) finds numbers with at most two prime factors, all greater than $X^{1/8}$, in $(x-h\log X,x]$ for almost all $x\in(X/2,X]$ when $h\to\infty$ with $2\le h\le X^{1/100}$. That condition includes primes, which cannot supply the required composite.

Here is the strategy. At scale $K$ we seek a composite among the next $K$ integers with least prime factor greater than $K^2$. An exception forces a negative deviation of a sieve sum throughout a right neighborhood of length comparable to $K$. For the initial scale on $[X,2X]$ we use a factorization of the sieve polynomial and Watt's estimate for a twisted fourth moment. For arbitrary translates we start with a smaller scale accessible by the additive large sieve. At each later scale, the average of a squared deviation can be summed over a set controlled by the previous neighborhood. An even moment estimate from Bloom and Maynard's rational energy bound controls the resulting error. This gives a common iteration with different starting exponents.

All logarithms are natural. We write $e(x)=\exp(2\pi i x)$, $\|x\|$ for distance to the nearest integer and $x_+=\max(x,0)$. Constants may depend on fixed sieve parameters, moment orders and loss exponents. We use $\xi>0$ for arbitrarily small fixed losses within the proof.

## 2. A sieve weight that forces compositeness

Fix $0<\eta<1$ and take a large integer $K$. Write

$$
z=K^2,\quad P=K^{2+\eta},\quad D=K^{4+\eta},\quad R=PD=K^{6+2\eta}.
$$

For squarefree $d=p_1\cdots p_r$ with $z>p_1>\cdots>p_r$ put $\lambda_d=(-1)^r$ if

$$
p_1\cdots p_{j-1}p_j^3<D\qquad\text{for all even }j\le r.
\tag{2}
$$

Include $\lambda_1=1$ and set all other coefficients to zero. On this support

$$
p_1\cdots p_{j-1}p_j^2<D\qquad(1\le j\le r).
\tag{3}
$$

For $j=1$ use $z^2<D$, for even $j$ use (2), and for odd $j>1$ use $p_{j-1}p_j^2<p_{j-1}^3$ and (2) at $j-1$. In particular $d<D$.

For each $m\ge1$ we have

$$
\sum_{d\mid m}\lambda_d\le\mathbf1_{\{(m,\prod_{p<z}p)=1\}}.
$$

Indeed, in full inclusion–exclusion over the distinct primes of $m$ below $z$, group deleted terms by the first prefix failing (2). That prefix has even length and positive sign. Summing over all subsets of the remaining smaller primes multiplies it by zero or one. Thus the deleted total is nonnegative.

The main term for these Rosser lower weights in dimension one satisfies

$$
\sum_d\frac{\lambda_d}{d}
\ge(f(s)+o(1))\prod_{p<z}(1-1/p)\gg_\eta\frac1{\log K},
\qquad
s=\frac{\log D}{\log z}=2+\frac\eta2,\quad
f(s)=\frac{2e^{\gamma_{\rm E}}\log(s-1)}s.
\tag{4}
$$

Here $\gamma_{\rm E}$ is Euler's constant. We use the proof of [Iwaniec, *Rosser's sieve*, Acta Arith. 36 (1980), 171–202, Theorem 1](https://doi.org/10.4064/aa-36-2-171-202) with dimension one, $\omega(p)=1$, $y=D$ and sieving limit $\beta=2$. In that paper the lower sign in (3.6) rejects a prefix $d'=p_1\cdots p_j$ precisely when $j$ is even and $d'p_j^2\ge D$. Thus the sum in (4) is Iwaniec's $S^-$. His (4.2) and (9.1) with the definition of $f$ on p. 202 give the lower estimate for this main term. The constants on p. 173 and in Table 2, together with (1.8)–(1.9), give $f(2)=0$ and $(sf(s))'=2e^{\gamma_{\rm E}}/(s-1)$ for $2<s<4$. Mertens' product estimate gives the dimension hypothesis

$$
\prod_{w\le p<z}(1-1/p)^{-1}
\le \frac{\log z}{\log w}\left(1+O(1/\log w)\right)
\qquad(2\le w<z),
$$

and $2<s<4$ gives the displayed positive value of $f(s)$.

Distinguish a prime above the sieve threshold by setting

$$
W(m)=\left(\sum_{\substack{z<p\le P\\p\mid m}}1\right)\sum_{d\mid m}\lambda_d
=\sum_{\substack{r\le R\\r\mid m}}\alpha_r,\qquad
\mu=\sum_{r\le R}\frac{\alpha_r}{r}.
$$

Every nonzero contribution $r=pd$ has a unique prime above $z$, so $|\alpha_r|\le1$. By (4) and Mertens' reciprocal prime sum,

$$
\mu=\left(\sum_{z<p\le P}\frac1p\right)\sum_d\frac{\lambda_d}{d}
\gg_\eta\frac1{\log K},
\qquad
\sum_{z<p\le P}\frac1p=\log(1+\eta/2)+o(1).
\tag{5}
$$

If $m>P$ and $W(m)>0$, then $m$ has a proper prime divisor in $(z,P]$ and none below $z$. Since $z=K^2$ is composite, $P^-(m)>K^2$ strictly. Thus for $n\in E$ with $n>P$ every $W(n+j)$ for $1\le j\le K$ is nonpositive.

## 3. The initial bound on a dyadic interval

**Block lemma.** Fix $0<\theta<5/53$. For sufficiently large $X$ put $K=\lfloor X^\theta\rfloor$. Call $n\in[X,2X]\cap\mathbb Z$ bad if no $1\le j\le K$ makes $n+j$ composite with $P^-(n+j)>K^2$. Divide the integers in this interval consecutively into blocks of length $L=\lfloor K/4\rfloor$, allowing a shorter final block. For each $\xi>0$ the number of blocks containing a bad point is

$$
\ll_{\theta,\xi} X^{1+\xi}/K^2.
\tag{6}
$$

Every exception in this interval is bad. To prove the lemma choose fixed $0<\eta<1$ and $0<\rho<2/5$ so small that

$$
\theta(53/5+4\eta+2\rho)<1.
\tag{7}
$$

Use Section 2 with this $\eta$. Put $\mathcal Q(s)=\sum_{z<p\le P}p^{-s}$ and $\mathcal L(s)=\sum_d\lambda_d d^{-s}$. For $\operatorname{Re}s>1$ the Dirichlet series of $W$ is $\zeta(s)\mathcal Q(s)\mathcal L(s)$ by coprimality of $p$ and $d$. Its residue at one is $\mu$.

### 3.1. Separating the variables in the sieve polynomial

Let $A=K^{2/5}$, $B_0=D/A$ and $B=B_0K^\rho$. We claim a finite exact decomposition

$$
\begin{aligned}
\mathcal L(s)&=\sum_i c_i U_i(s)V_i(s),\qquad
\sum_i|c_i|\ll_{\eta,\rho}(\log K)^{O_{\eta,\rho}(1)},\\
U_i(s)&=\sum_{a\le A}u_i(a)a^{-s},\qquad
V_i(s)=\sum_{b\le B}v_i(b)b^{-s},\qquad
|u_i(a)|,|v_i(b)|\le1 .
\end{aligned}
\tag{8}
$$

Starting at $a=b=1$, process the primes of a supported $d$ in decreasing order. While $A/a>K^\rho$, assign $p_j$ to $a$ if $p_j\le A/a$ and to $b$ otherwise, multiplying the chosen variable by $p_j$. When $A/a\le K^\rho$ assign all remaining primes to $b$. Before this stopping condition, (3) gives

$$
(A/a)(B_0/b)=D/(ab)>p_j^2 .
$$

If the prime fails to fit in $a$ it therefore fits in $b$ with $b$ still at most $B_0$. If the stopping condition is reached, the final $b=d/a\le B_0K^\rho$. Before stopping every prime assigned to $b$ exceeds $K^\rho$, so there are at most $(4+\eta)/\rho$ such primes.

We explain why the resulting partition can be imposed by a bounded number of comparisons between functions of separate variables. Fix the number $v$ of individual primes assigned to $b$ before stopping. Fix the lengths $r_0,\ldots,r_v$ of the intervening runs of primes from $a$, allowing empty runs. The order is $r_0$ primes from $a$, one from $b$, $r_1$ from $a$, and so on up to $r_v$ from $a$, followed by a final run from $b$. Record whether that final run is empty. Since each $r_i\le\log A/\log 2$, the total number of patterns is at most a fixed power of $\log K$.

For each pattern, impose squarefreeness, prime bounds and counts on $a$ and $b$ separately, using their own decreasing prime lists. The final run has whatever length remains in $b$, consistent with the empty or nonempty flag. Check strict decrease across adjacent nonempty runs. This excludes shared primes as well. The requirement $A/a_{\rm prev}>K^\rho$ before each pre-stopping step uses only the previous $a$-prefix. Each assignment to $a$ fits automatically since $a\le A$. For each individual $b$-prime require $p>A/a_{\rm prev}$. If the final run is nonempty require $A/a\le K^\rho$. An empty final run permits stopping exactly at the end or never reaching the condition. These tests recover the deterministic assignment.

In a run from $a$, the product $b'$ of preceding primes from $b$ is fixed by $b$. All tests (2) within the run reduce to

$$
\max_{\substack{j\ {\rm in\ the\ run}\\ j\ {\rm even}}}
(a_{<j}p_j^3)<D/b',
$$

where $a_{<j}$ is the product of all earlier primes from $a$. Omit the test if the set is empty. The maximum on the left uses only $a$. Interchange the roles for a run from $b$, including its variable-length final run whose starting parity is fixed. Thus the number of comparisons between the variables is bounded in terms of $\eta,\rho$. The sign of an accepted product is $\mu_{\rm M}(a)\mu_{\rm M}(b)$ with $\mu_{\rm M}$ the Möbius function.

For any one comparison $F(a)<G(b)$ rank the possible values together, assigning equal ranks to ties. They use at most $N=\lfloor A\rfloor+\lfloor B\rfloor$ ranks. On the cyclic group of order $2N+1$ take the indicator of $[1,N]$ evaluated at $\operatorname{rank}G(b)-\operatorname{rank}F(a)$. This tests the comparison exactly since the absolute rank difference is below $N$. Each Fourier term separates into two phases of modulus one. For $1\le h\le2N$ the normalized Fourier coefficient has modulus $\ll1/\min(h,2N+1-h)$ by geometric summation, and the zero coefficient is at most one. The sum of the moduli is $O(\log K)$. A weak comparison includes rank difference zero. Multiply the expansions and sum over the patterns. All one-variable restrictions and signs enter the bounded coefficients. Strict order and the deterministic assignment give exactly one accepted representation for each supported $d$. This proves (8).

### 3.2. The twisted mean square

Set $T=8X/K$. We will show for every $Y\ge T$ that

$$
\int_{-Y}^Y|\zeta\mathcal Q\mathcal L|^2\,dt\ll_{\theta,\xi}Y^{1+\xi},
\tag{9}
$$

where the functions in the integrand are evaluated at $1/2+it$. We use [Watt, *Kloosterman sums and a mean value for Dirichlet polynomials*, J. Number Theory 53 (1995), 179–210](https://doi.org/10.1006/jnth.1995.1086), in the form stated by [Ivić and Zhai, Lemma 3.1, equation (3.2)](https://ac.inf.elte.hu/Vol_038_2012/233_38.pdf#page=4). For complex coefficients and $M,Y\ge1$ it gives

$$
\int_0^Y|\zeta(1/2+it)|^4
\left|\sum_{m\le M}a_m m^{-it}\right|^2dt
\ll_\xi Y^{1+\xi}M(1+M^2Y^{-1/2})\max_{m\le M}|a_m|^2.
\tag{10}
$$

Conjugating the coefficients allows either sign of $t$.

For each term of (8) put $C_i=\mathcal Q U_i$. The coefficients of $C_i$ are bounded in modulus by the divisor function $\tau(m)$ and those of $C_i V_i^2$ by $\tau_4(m)$, the number of ordered factorizations into four positive integers. Their lengths are bounded by $PA$ and $PAB^2$. By (7),

$$
(PA)^4=K^{48/5+4\eta}\le T,\qquad
PAB^2=K^{48/5+3\eta+2\rho}\le T.
\tag{11}
$$

On a dyadic piece $M/2<m\le M$ of $C_i(1/2+it)$ the coefficient of $m^{-it}$ is $\ll_\xi M^{-1/2+\xi}$ by the divisor bound. Its squared modulus cancels the factor $M$ in (10) up to $M^{2\xi}$, and $M\le2Y^{1/4}$. Summing the pieces by the triangle inequality in $L^2$ and starting with a smaller loss gives

$$
\int_{-Y}^Y|\zeta|^4 |C_i|^2\,dt\ll_\xi Y^{1+\xi}.
$$

The ordinary mean square bound for a Dirichlet polynomial of length at most $Y$ gives

$$
\int_{-Y}^Y|C_i V_i^2|^2\,dt\ll_\xi Y^{1+\xi}.
$$

For completeness, expanding the square of $\sum_{m\le Y}a_m m^{-it}$ gives diagonal contribution $2Y\sum |a_m|^2$. For $m\ne n$ the integral of the phase is $O(1/|\log(m/n)|)=O(Y/|m-n|)$. Using $2|a_m a_n|\le|a_m|^2+|a_n|^2$ gives a total bound $O(Y\log(2Y)\sum|a_m|^2)$. Here $\sum|a_m|^2\le\sum_{m\le Y}\tau_4(m)^2/m\ll_\xi Y^\xi$ for every $\xi>0$.

Cauchy–Schwarz now gives

$$
\int_{-Y}^Y|\zeta C_i V_i|^2\,dt
\le\left(\int_{-Y}^Y|\zeta|^4|C_i|^2\,dt\right)^{1/2}
\left(\int_{-Y}^Y|C_i V_i^2|^2\,dt\right)^{1/2}.
$$

Use (8), the $L^2$ triangle inequality and a smaller initial loss to absorb the fixed power of $\log K$. This proves (9).

### 3.3. From Mellin inversion to blocks

Take a nonnegative smooth $g$ compactly supported in $(0,1)$ with integral one. Write $h=1/T$, $G(u)=g((u-1)/h)$ and $S(x)=\sum_{m\ge1}W(m)G(m/x)$. The Mellin transform $\widehat G(s)=\int_0^\infty G(u)u^{s-1}\,du$ has $\widehat G(1)=h$ and

$$
|\widehat G(1/2+it)|\ll_J h(1+h|t|)^{-J}
$$

for each fixed positive integer $J$, by repeated integration by parts in $\log u$. In Mellin inversion move the line from $\operatorname{Re}s>1$ to $1/2$. The only pole crossed is that of $\zeta$ at one, since the two polynomials are finite. The rapid decay in the strip dominates the polynomial growth of $\zeta$. Thus

$$
S(x)-h\mu x=\frac1{2\pi}\int_{\mathbb R}
\widehat G(1/2+it)\,(\zeta\mathcal Q\mathcal L)(1/2+it)\,x^{1/2+it}\,dt.
$$

Apply Plancherel in $\log x$ to $(S(x)-h\mu x)/\sqrt x$. On $[X,3X]$, replacing the resulting measure $dx/x^2$ by $dx$ costs $O(X^2)$. Using (9) for $|t|\le T$ and for successive dyadic ranges beyond $T$ gives

$$
\begin{aligned}
\int_X^{3X}|S(x)-h\mu x|^2\,dx
&\ll X^2\int_{\mathbb R}|\widehat G\zeta\mathcal Q\mathcal L|^2\,dt\\
&\ll_{\theta,\xi} X^2h^2T^{1+\xi}\ll_{\theta,\xi}X^{1+\xi}K.
\end{aligned}
\tag{12}
$$

For bad $n$ and $n\le x\le n+K/4$, a nonzero summand has

$$
n<m<x(1+h)\le n+K/4+3K/8<n+K .
$$

Also $m>X>P$ by (7) for large $X$. Section 2 gives $W(m)\le0$ and hence $S(x)\le0$. Thus $|S(x)-h\mu x|\ge h\mu X\gg_\eta K/\log K$. Select one bad point $n$ per block containing one. The real intervals $[n,n+L]$ lie in $[X,3X]$ and overlap at most twice, because selected points with a full intervening block are separated by at least $L+1$. If $M_0$ blocks were selected, (12) gives

$$
M_0 L(K/\log K)^2\ll_{\theta,\xi} X^{1+\xi}K .
$$

Absorbing the logarithm into an arbitrarily small power proves (6).

## 4. Moments on arbitrary translates

The estimates in this section apply on all integer intervals, including those with negative endpoints. We will use the dual additive large sieve. If frequencies $\alpha$ on $\mathbb R/\mathbb Z$ are separated by at least $\Delta>0$, then for an interval $\mathcal J$ of $Y$ consecutive integers,

$$
\sum_{t\in\mathcal J}\left|\sum_\alpha b_\alpha e(t\alpha)\right|^2
\ll(Y+\Delta^{-1})\sum_\alpha |b_\alpha|^2.
\tag{13}
$$

For a direct proof absorb the initial translate into the phases of the coefficients so $\mathcal J=[0,Y-1]\cap\mathbb Z$. Majorize its indicator by $2(1-|t|/N)_+$ with $N=2Y$. The Fourier transform of the triangular weight is the Fejér kernel $N^{-1}|\sum_{j=0}^{N-1}e(jx)|^2\ll N/(1+N^2\|x\|^2)$. For fixed $\alpha$ the sum of these bounds over $x=\alpha-\beta$ is $\ll N+\Delta^{-1}$ by spacing and comparison with an integral. Expand the square and use $2|b_\alpha b_\beta|\le|b_\alpha|^2+|b_\beta|^2$ to get (13).

### 4.1. An even moment consequence of the rational energy estimate

Let $U(t)$ be a finite exponential sum with distinct nonzero reduced rational frequencies $a/q$ modulo one, $2\le q\le Q$, and coefficients of modulus at most $M/q$. For $H\ge2$ an integer put $V(t)=H^{-1}\sum_{h=1}^H U(t+h)$. For each fixed positive even integer $p$,

$$
\sum_{t\in\mathcal J}|V(t)|^p
\ll_p (Y+Q^p)(\log(2Q))^{O_p(1)} M^p H^{-p/2}.
\tag{14}
$$

We derive this from [Bloom and Maynard, *A new upper bound for sets with no square differences*, Theorem 2](https://arxiv.org/pdf/2011.13266#page=2) and (13). See also [Bloom and Kuperberg, *Odd moments and adding fractions*, §1.3](https://arxiv.org/pdf/2312.09021#page=5) for the even case and its connection to adding fractions.

Choose representatives $0<|a|\le q/2$ with a single representative for $1/2$. Geometric summation bounds the averaged coefficient by $O(M\min(q^{-1},(H|a|)^{-1}))$. Group the frequencies by dyadic ranges $B\le q<2B$ and $A\le |a|<2A$. Map each negative frequency into $[0,1)$ modulo one. The resulting set $\mathcal B$ has at most $O(A)$ reduced fractions per denominator and denominators at most $2B$.

Write $p=2m$. For $u\in\mathbb Q$ let $r_m(u)$ count ordered $m$-tuples from $\mathcal B$ with real sum $u$. For $m\ge2$ apply the cited theorem with denominator bound $2B\ge4$ and at most $O(A)$ fractions per denominator. This gives

$$
\sum_u r_m(u)^2\ll_m (AB)^m(\log(2Q))^{O_m(1)} .
$$

For $m=1$ this follows from $|\mathcal B|\ll AB$. Equality of sums modulo one permits only $O_m(1)$ integer differences $j$ since the sums lie in $[0,m)$. Each $\sum_u r_m(u)r_m(u+j)$ is bounded by $\sum_u r_m(u)^2$ by Cauchy–Schwarz.

Let $V_{A,B}$ be the part of $V$ in this group. Raise it to the $m$-th power and combine equal frequencies modulo one. By the preceding count the squared coefficient norm is

$$
\ll_m (\log(2Q))^{O_m(1)}
\left(M\sqrt{AB}\min(B^{-1},(HA)^{-1})\right)^{2m}
\ll_m(\log(2Q))^{O_m(1)}M^{2m}H^{-m},
$$

since the minimum is at most the geometric mean. The new frequencies have denominators at most $Q^m$, so distinct ones are at circular distance at least $Q^{-2m}$. Apply (13) to $V_{A,B}^m$ and then the $\ell^p$ triangle inequality over $O((\log(2Q))^2)$ groups. This proves (14).

### 4.2. Fourier coefficients of a squared sieve sum

Use the weight in Section 2, extended to all integers via its finite divisor expansion. Write $L=\lfloor K/4\rfloor$ and

$$
F(t)=\sum_{j=1}^L(W(t+j)-\mu),\qquad S_L(x)=\sum_{j=1}^Le(jx).
$$

The expansion $\mathbf1_{\{r\mid m\}}=r^{-1}\sum_{a\bmod r}e(am/r)$ shows that $F$ has zero constant term. At the nonzero reduced frequency $a/q$ its coefficient is

$$
C_q S_L(a/q),\qquad
C_q=\sum_{\substack{r\le R\\q\mid r}}\frac{\alpha_r}{r},\qquad
|C_q|\le\frac{1+\log R}{q}\quad(2\le q\le R).
$$

Let $\gamma$ be the constant term of $F^2$, equal to the sum of squared coefficient moduli since $F$ is real. For $u=L\bmod q$ in $[0,q)$, complete periods give zero at nonzero frequencies and orthogonality on the last $u$ terms gives

$$
\sum_{a=1}^{q-1}|S_L(a/q)|^2=u(q-u)\le qL.
$$

It follows that

$$
\gamma\le L(1+\log R)^3,\qquad
\sum_{t\in\mathcal J}|F(t)|^2\ll(Y+R^2)L(1+\log R)^3 .
\tag{15}
$$

The second inequality is (13) with separation $R^{-2}$.

To bound each coefficient of $F^2-\gamma$, fix two denominators $r,s$ of frequencies in $F$. The map

$$
(a\bmod r,b\bmod s)\longmapsto a/r+b/s\pmod 1
$$

has image of order $d=\operatorname{lcm}(r,s)$, since $d/r$ and $d/s$ are coprime. Its kernel has size $rs/d=\gcd(r,s)$. Restricting to reduced fractions can only decrease the size of each fiber. For a fixed reduced target of denominator $q$, there is no contribution unless $q\mid d$. Otherwise the contribution has modulus at most $L^2(1+\log R)^2/d$ by $|S_L|\le L$. At most $\tau(d)^2$ ordered pairs have this least common multiple. Thus for $2\le q\le R^2$ the coefficient has modulus

$$
\le L^2(1+\log R)^2\sum_{\substack{d\le R^2\\ q\mid d}}\frac{\tau(d)^2}{d}
\ll_\xi L^2 R^\xi/q.
$$

Here we used $\tau(d)\ll_\xi d^\xi$ with a sufficiently small initial exponent and summed a harmonic series. There are no larger denominators. Apply (14) to $U=F^2-\gamma$ with $Q=\lfloor R^2\rfloor$, reducing the internal loss for each fixed $p$. With $G_H(t)=H^{-1}\sum_{h=1}^H F(t+h)^2$ we obtain

$$
\sum_{t\in\mathcal J}|G_H(t)-\gamma|^p
\ll_{p,\xi}(Y+R^{2p})R^\xi K^{2p}H^{-p/2}.
\tag{16}
$$

## 5. Iterating over right neighborhoods

Let $I$ consist of $X$ consecutive positive integers, or of the integers in $[X,2X]$ for the dyadic estimate. Take a fixed finite sequence $1>a_0>a_1>\cdots>a_m>0$ and put

$$
K_i=\lfloor X^{a_i}\rfloor,\quad L_i=\lfloor K_i/4\rfloor,\quad
R_i=K_i^{6+2\eta},\quad S_i=\sum_{j=0}^i a_j .
$$

At each scale construct $W_i,\mu_i,F_i,\gamma_i$ as in Sections 2 and 4 with a common $\eta$. Discard at most $K_0^{2+\eta}$ integers by restricting to

$$
E'=\{n\in E\cap I:n>K_0^{2+\eta}\}.
$$

For every scale let

$$
D_i=\bigcup_{n\in E'}([n,n+L_i-1]\cap\mathbb Z),\qquad N_i=|D_i|.
$$

If $t\in D_i$ choose a corresponding $n$. For $1\le j\le L_i$ the difference $k=t+j-n$ satisfies $1\le k\le2L_i-1\le K_i$. Also $t+j>K_i^{2+\eta}$. A positive $W_i(t+j)$ would give a composite with least prime factor greater than $K_i^2\ge k^2$, contrary to $n\in E$. Therefore

$$
F_i(t)\le-L_i\mu_i,\qquad |F_i(t)|\gg_\eta K_i/\log K_i\qquad(t\in D_i).
\tag{17}
$$

For $i\ge1$ let $H=L_{i-1}$ and $D'_{i-1}=D_{i-1}\cup(D_{i-1}-H)$. Then $|D'_{i-1}|\le2N_{i-1}$. For each $t\in D_i$ all $H$ points $t-h$ for $1\le h\le H$ belong to $D'_{i-1}$, since the two intervals starting at $n-H$ and $n$ cover $[n-H,n+H-1]\cap\mathbb Z$. Consequently

$$
\sum_{t\in D_i}F_i(t)^2\le
\sum_{x\in D'_{i-1}}\frac1H\sum_{h=1}^H F_i(x+h)^2.
\tag{18}
$$

Every term on the left occurs at all $H$ shifts on the right before division by $H$, and all extra terms are nonnegative. Crucially the neighborhoods are formed from the same $E'$.

The set $D'_{i-1}$ lies in an integer interval of length $O(X)$. Subtract $\gamma_i$ inside the outer sum in (18). The constant part is $\ll N_{i-1}K_i(1+\log R_i)^3$ by (15). By Hölder and (16), for each fixed even integer $p_i\ge2$ the remaining sum is at most

$$
\ll_{p_i,\xi} N_{i-1}^{1-1/p_i}
(X+R_i^{2p_i})^{1/p_i} R_i^{\xi/p_i}K_i^2H^{-1/2}.
$$

Using (17) and absorbing logarithms and small powers gives

$$
N_i\ll_\xi X^\xi\left(
\frac{N_{i-1}}{K_i}+
N_{i-1}^{1-1/p_i}(X+R_i^{2p_i})^{1/p_i}H^{-1/2}
\right).
\tag{19}
$$

In particular if $N_0\ll_\xi X^{1-a_0+\xi}$, a sufficient condition for $N_i\ll_\xi X^{1-S_i+\xi}$ at every step is

$$
a_i+\frac{S_{i-1}}{p_i}
+\left((12+4\eta)a_i-\frac1{p_i}\right)_+
\le\frac{a_{i-1}}2\qquad(1\le i\le m).
\tag{20}
$$

Indeed, inserting the previous bound in (19), the first term has exponent $1-S_i$ apart from losses. The second has exponent

$$
1-S_{i-1}+\frac{S_{i-1}}{p_i}
+\left((12+4\eta)a_i-\frac1{p_i}\right)_+-\frac{a_{i-1}}2 .
$$

Condition (20) makes this at most $1-S_i$. The number of steps is fixed, so the losses can be divided among them in advance, for example by taking each at most $\xi/(m+1)$.

### Starting the iteration

Fix $0<\delta<1/2$ and use $\eta=\delta$ in (19).

For an **arbitrary translate** take $a_0=(1-\delta)/12$. Then $R_0^2\le X$ since $(12+4\delta)(1-\delta)\le12$. On an interval of length $O(X)$ containing $D_0$, (15) gives a second moment $\ll X K_0(1+\log R_0)^3$. Dividing by the squared lower bound in (17) gives $N_0\ll_\xi X^{1-a_0+\xi}$ uniformly in the starting point.

On a **dyadic interval** take $a_0=(1-\delta)5/53$. Apply the block lemma with $\theta=a_0$. Its proof uses its own auxiliary sieve parameters satisfying (7), independent of $\eta$ in (19). Each block containing a member of $E'$ is among those counted by (6). All right neighborhoods of length $L_0$ from one such block together contain at most $2L_0$ integers. Thus

$$
N_0\ll_\xi L_0 X^{1+\xi}/K_0^2\ll_\xi X^{1-a_0+\xi}.
$$

This is the only use of the location of the interval in the iteration.

## 6. Choice of scales and conclusion

Set $a_i=(1-\delta)b_i$ and $B_i=\sum_{j=0}^i b_j$. The choices below have $4p_i b_i\le1$ for $i\ge1$. Therefore

$$
(12+4\delta)(1-\delta)b_i-1/p_i
\le(1-\delta)(12b_i-1/p_i),
$$

because $4(1-\delta)b_i\le1/p_i$. Taking positive parts shows that it suffices to verify

$$
b_i+B_{i-1}/p_i+(12b_i-1/p_i)_+\le b_{i-1}/2 .
\tag{21}
$$

**Dyadic scales.** Choose

$$
b_0=\frac5{53},\quad p_1=4,\quad b_1=\frac{29}{1378},
\qquad
p_i=20\cdot5^{i-2},\quad b_i=\frac1{12p_i}\quad(i\ge2).
$$

At the first step $4p_1b_1=464/1378<1$, $12b_1>1/4$, and $13b_1=(1+b_0)/4$, so (21) is an equality. We have $B_1=3/26$. For $i\ge2$, $4p_ib_i=1/3$ and (21) becomes $1/12+B_{i-1}\le p_i b_{i-1}/2$. At $i=2$ this is $31/156\le145/689$. The total sum is

$$
B_\infty=\frac3{26}+\frac1{240}\frac54
=\frac3{26}+\frac1{192}=\frac{301}{2496}<\frac18 .
$$

For $i\ge3$ we have $p_i b_{i-1}/2=5/24$ and $1/12+B_{i-1}<1/12+1/8=5/24$.

**Translated scales.** Choose

$$
b_0=\frac1{12},\quad p_1=4,\quad p_2=18,\quad
p_i=84\cdot5^{i-3}\quad(i\ge3),\qquad
b_i=\frac1{12p_i}\quad(i\ge1).
$$

Now $4p_i b_i=1/3$ at every step. The two sides of $1/12+B_{i-1}\le p_i b_{i-1}/2$ are both $1/6$ at the first step and both $3/16$ at the second. At the third they are $83/432$ and $84/432$. We have

$$
B_\infty=\frac1{12}+\frac1{48}+\frac1{216}+\frac5{4032}
=\frac{1331}{12096}<\frac18 .
$$

For $i\ge4$ the same comparison with $5/24$ proves (21).

In both choices the $b_i$ are strictly decreasing and all moment orders are positive even integers. Given $\varepsilon>0$, first truncate to a fixed finite $m$ with $B_\infty-B_m<\varepsilon/4$. Then fix $\delta>0$ small enough that $B_\infty-(1-\delta)B_m<\varepsilon/2$. Use a total loss at most $\varepsilon/2$ in the iteration. No uniformity over unbounded moment orders is needed. For sufficiently large $X$ the integer parts affect only constants. Since $E'\subset D_m$ and $(2+\delta)a_0<1/4$, the discarded integers are absorbed. We obtain $O_\varepsilon(X^{1-B_\infty+\varepsilon})$ in each setting. In the dyadic case sum over the intervals with endpoints successive powers of two up to the last one meeting $[1,X]$, absorbing the finitely many small cases in the constant. The two values of $1-B_\infty$ give (1).

## Appendix. A parity obstruction for bounded divisor weights

The weight in Section 2 uses moduli up to $R=z^{3+\eta}$. The following application of the sieve parity principle explains the significance of the exponent three for this particular type of weight. It is independent of the proof of (1).

Fix $0<\kappa<3$ and let $z\ge2$. Suppose $1\le D'\le z^{3-\kappa}$ and

$$
U(m)=\sum_{\substack{d\mid m\\ d\le D'}}c_d,\qquad c_d\in\mathbb R,\qquad |c_d|\le1 .
$$

Suppose that for all sufficiently large $m$ the weight is nonpositive whenever $m$ is prime or has a prime divisor at most $z$. The threshold for $m$ may depend on $z$. Then for every fixed $A>0$ there is a constant $C_{\kappa,A}$ such that

$$
\sum_{d\le D'}\frac{c_d}{d}\le C_{\kappa,A}(\log z)^{-A}.
$$

To prove this, testing a sufficiently large prime gives $c_1\le0$. Put $Y=z^{3-\kappa/2}$, so $D'<Y$ and $2Y<z^3$ for large $z$. Write $\lambda_{\rm L}(m)=(-1)^{\Omega(m)}$ for the Liouville function, with prime factors counted with multiplicity. In $(Y,2Y]$ any integer with an odd number of prime factors all exceeding $z$ is prime, so has $U(m)=c_1\le0$. If $m$ has a prime divisor at most $z$, multiply by a prime $P>D'$ large enough to pass the threshold. Divisibility by each $d\le D'$ is unchanged and $U(m)=U(mP)\le0$. Consequently

$$
\begin{aligned}
0&\ge\sum_{Y<m\le2Y}(1-\lambda_{\rm L}(m))U(m)\\
&=Y\sum_{d\le D'}\frac{c_d}{d}+O(D')
-\sum_{d\le D'}c_d\lambda_{\rm L}(d)
\sum_{Y/d<a\le2Y/d}\lambda_{\rm L}(a).
\end{aligned}
$$

The classical prime number theorem estimate for Möbius sums gives $\sum_{a\le x}\lambda_{\rm L}(a)\ll_B x/(\log x)^B$ for each fixed $B>0$. Indeed expand $\lambda_{\rm L}(a)=\sum_{v^2\mid a}\mu_{\rm M}(a/v^2)$, use the Möbius estimate for $v\le x^{1/4}$ and bound the remaining contribution by $\sum_{v>x^{1/4}}x/v^2\ll x^{3/4}$. Since $Y/d\ge z^{\kappa/2}$, the double sum is $O_{\kappa,B}(Y(\log z)^{1-B})$. Divide by $Y$, use $D'/Y\le z^{-\kappa/2}$ and choose $B>A+1$.

This is a one-sided restriction on a positive main term. Conversely (5) gives a positive main term $\gg_\eta1/\log K$ for each fixed $0<\eta<1$. One can let $\eta$ decrease in steps to zero, using each fixed value only above a threshold at which the main term is at least $(\log K)^{-2}$. This gives level $z^{3+o(1)}$ along $z=K^2$ with that logarithmic lower bound. The argument makes no optimality assertion for general sieve procedures or for weights whose sign is assumed only in a particular short interval.

---

This preprint gives a paper proof and has not been peer reviewed. The literature comparisons above concern the cited results as consulted on 17 December 2026. No priority or formal verification claim is made.
