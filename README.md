# Involutions avoiding 4321 and 4231 have a non-D-finite generating function

**Result.** Let F(x, y) count involutions avoiding both 4321 and 4231 by length (x) and number of descents (y). Then F(x, 1) has a meromorphic continuation along 0 < x < 1/2 with infinitely many distinct real poles accumulating at x = 1/2. Consequently both F(x, 1) and F(x, y) are non-D-finite.

This answers Question 8.17 of Barnabei, Castronuovo and Silimbani ([arXiv:2609.39952](https://arxiv.org/abs/2609.39952)), which their Section 9 lists as open. The proof is in `output/pdf/involution-poles.pdf`.

## Background

The class I_n(4321, 4231) is counted by [OEIS A399659](https://oeis.org/A399659): 1, 1, 2, 4, 8, 18, 38, 87, 192, 440, … In the paper it is the only family of involutions avoiding 4321 and another pattern of length four without a closed-form generating function. The authors express it as a continued fraction (Theorem 8.18, Corollary 8.19) and conjecture that it is not D-finite, since they found no linear recurrence among the first 421 coefficients.

## Proof outline

1. **Tridiagonal form.** Substitute x = s/(1 + s²). At y = 1, Theorem 8.18 becomes H(s) = F(x(s), 1) = (1 − s⁴)·(J(s)⁻¹)₀₀ for an explicit symmetric tridiagonal operator J(s).
2. **Meromorphic continuation.** Eliminating an invertible tail of J by a Schur complement gives H = (1 − s⁴)·D₁/D₀ with analytic determinants D₀, D₁ on |s| < 1. Every real zero of D₀ is a genuine pole.
3. **Infinitely many poles.** As s → 1 the diagonal entries tend to −2, so for any m the truncated matrix acquires at least m negative eigenvalues. Each eigenvalue crosses zero at a different parameter, which gives at least m distinct poles in (0, 1). These poles accumulate at s = 1, which corresponds to x = 1/2.
4. **Non-D-finiteness.** A D-finite function has only finitely many singularities, so F(x, 1) is not D-finite. Setting y = 1 in any differential equation satisfied by F(x, y) would give one for F(x, 1), so F(x, y) is not D-finite either.

## Numerical checks

`verify_4321_4231.py` computes the sequence in three independent ways and compares each with A399659: by brute-force enumeration (n ≤ 10), by counting admissible Motzkin paths (Definition 8.2, n ≤ 32) and by exact expansion of the continued fraction (Corollary 8.19). It then evaluates F(0.3) both from the series and from a truncation of the continued fraction. It locates the first real poles through jumps in the number of negative eigenvalues of the truncated matrix, compares them with Guttmann's estimates (1/x₁ ≈ 2.34824, 1/x₂ ≈ 2.1484), and prints that eigenvalue count as s approaches 1, which illustrates step 3.

```bash
pip install numpy
python3 verify_4321_4231.py
```

## Files

- `output/pdf/involution-poles.pdf`: research note with the full proof (27 November 2026)
- `verify_4321_4231.py`: numerical checks
- `formal/`, `output/`: supporting material

## Status

Not peer reviewed. Searches on 27 November 2026 by title, arXiv identifier, question number and OEIS identifier found no earlier resolution, so priority is subject to the limits of that search.

## References

1. M. Barnabei, N. Castronuovo, M. Silimbani, *Involutions avoiding 4321 and another pattern of length four*, arXiv:2609.39952v1 (2026).
2. N. Castronuovo, OEIS A399659 (2026).
