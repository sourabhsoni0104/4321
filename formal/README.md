# A Lean proof of non-D-finiteness for the involution continued fraction

Lean checks that the Taylor series of the explicit continued fraction in Barnabei, Castronuovo and Silimbani's Theorem 8.18, specialized at $y=1$, satisfies no nonzero homogeneous linear differential equation with polynomial coefficients in $x$. This is an unconditional theorem about that fraction. The theorem for the permutation counts takes the authors' enumeration identity as an explicit hypothesis. [Original preprint, Question 8.17 and Theorem 8.18](https://arxiv.org/html/2609.39952v1)

## Exact statements

Both declarations below are in the namespace `InvolutionPoles`. Their proofs are in [Counting.lean](InvolutionPoles/Counting.lean).

```lean
theorem fraction_series_non_dfinite : ¬ HasFormalODE fractionCoeff

theorem conjecture_of_enumeration (enumeration : ∀ n, counts n = fractionCoeff n) :
    (¬ HasFormalODE counts) ∧ (¬ HasFormalODE descentPolynomial)
```

- `counts n` counts self-inverse permutations on `Fin n` avoiding 4321 and 4231. The forbidden subsequences of length four have the largest entry first and the smallest entry last. The two possible orders of the middle entries give exactly the two forbidden patterns.
- `descentPolynomial n` sums $y^{\mathrm{des}(\pi)}$ over those same permutations. Lean proves that evaluating it at one gives `counts n`.
- `fractionCoeff n` is the $n$-th derivative of `CF.G` at zero divided by $n!$. Lean proves that `CF.G` is analytic at zero.
- `HasFormalODE a` means there are finitely many **distinct** pairs $(j,k)$ and coefficients $c_{jk}$, at least one nonzero, for which every coefficient of $\sum_{j,k} c_{jk}x^j(d/dx)^k\sum_n a_n x^n$ vanishes. The scalar ring is the complex numbers for the univariate result and the polynomial ring in $y$ for the descent refinement. A bivariate D-finite series would in particular satisfy such an equation in $x$.

The named hypothesis can be audited separately. To obtain a closed theorem about the permutations from these files, the remaining proof obligation is

```lean
∀ n, InvolutionPoles.counts n = InvolutionPoles.fractionCoeff n
```

Mathematically this identifies the ordinary counting series with the Taylor expansion of the fraction in the original variable. The authors derive their fraction from a functional equation for the restricted involutions. Their combinatorial derivation and its coefficientwise identification with this implementation are outside the kernel-checked argument in this package. [Original derivation, Section 8.2](https://arxiv.org/html/2609.39952v1)

## Which fraction Lean uses

Put $q=s^2$, $c=(1-q)^2$ and $x=s/(1+s^2)$. The diagonal and adjacent entries are

$$
a_0=1-q-s,\qquad a_j=c-s(1+q)q^j\quad(j\ge1),\qquad b_j=sq^{j+1}.
$$

The depth-zero reciprocal tail is zero. At depth $L+1$ the reciprocal tail at $j$ is $1/(a_j-b_j^2 R_{j+1,L})$. The germ in $s$ is $1-s^4$ times the limit of the reciprocal tails at $j=0$. The germ `CF.G` is that function expressed in $x$, using the inverse of $s\mapsto s/(1+s^2)$ on its unit-disk image. Lean defines the functions globally to use mathlib's derivative API. The theorems use the germ at zero and explicitly justified continuations.

## How the proof works

1. [AnalyticTail.lean](InvolutionPoles/AnalyticTail.lean) proves uniform convergence and holomorphicity of the normalized reciprocal tails on each open disk of radius $r<1$ with $r>0$. Sufficiently far down the fraction, each update contracts distances by at most $1/4$ on the bounded region containing all truncations.
2. [SturmCrossings.lean](InvolutionPoles/SturmCrossings.lean) uses sign changes to count distinct denominator zeros. An interior zero of a tridiagonal determinant recurrence has neighbors of opposite signs. Its two adjacent edges therefore contribute one sign change in total, including when the zero itself changes sign. Only a terminal zero can change the total. This replaces the eigenvalue-continuity argument in the manuscript.
3. [ContinuedFraction.lean](InvolutionPoles/ContinuedFraction.lean) inserts the analytic tail into a finite determinant recurrence and identifies the resulting quotient with the germ of the infinite fraction. For every $m$, a single such continuation has at least $m$ distinct real denominator zeros with nonzero numerator. The change of variable preserves the pole orders. A purported differential equation would give more distinct roots of its leading polynomial than that polynomial has.
4. [Obstructions.lean](InvolutionPoles/Obstructions.lean) supplies the meromorphic-order argument for differential equations, the adjacent-minor noncancellation proof, and specialization at $y=1$. The specialization proof removes any common factor $y-1$ from a relation, so at least one coefficient survives evaluation.
5. [Counting.lean](InvolutionPoles/Counting.lean) passes from formal coefficient equations to analytic equations for the germ, using convergent Taylor series for the derivatives. It then states exactly how the enumeration identity implies both conjectured non-D-finiteness conclusions.

## Reproduce the verification

The project pins Lean 4.36.0 and mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. With Elan and Lake available, run the following from this directory. Fetching the cache on a fresh machine requires network access.

```sh
lake exe cache get Mathlib.Analysis.Meromorphic.Order Mathlib.Analysis.Complex.Polynomial.Basic Mathlib.Analysis.Complex.LocallyUniformLimit Mathlib.Analysis.Complex.TaylorSeries Mathlib.Topology.Order.IntermediateValue
lake build
for unit in AnalyticTail SturmCrossings Obstructions ContinuedFraction Counting
do
  lake env leanchecker --verbose "InvolutionPoles.$unit" || exit 1
done
lake env lean InvolutionPoles/Counting.lean
```

The final command prints the transitive axioms for the two main declarations. Both list only `propext`, `Classical.choice`, and `Quot.sound`. The enumeration identity appears as a quantified argument of the conditional theorem. The project declares no new axioms.

The verified build completed successfully. A kernel replay of each of the five proof modules also exited successfully. The per-module loop above was used because replaying all modules in one concurrent invocation crashed the replay tool during import on the verification machine.
