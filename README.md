# Involutions avoiding 4321 and 4231

Work on the class I_n(4321, 4231) from Section 8.2 of *Involutions avoiding 4321 and another pattern of length four* by M. Barnabei, N. Castronuovo and M. Silimbani ([arXiv:2609.39952](https://arxiv.org/abs/2609.39952)). It is the only family in that paper without a closed-form generating function. The authors express it as a continued fraction (Corollary 8.19) and ask whether it is non-D-finite (Question 8.17).

## Main result

<One or two sentences: what this repository establishes, and which file contains the proof.>

## What `verify_4321_4231.py` checks

It computes the counting sequence 1, 1, 2, 4, 8, 18, 38, 87, 192, 440, … in three independent ways and compares each with the first 33 terms recorded in the OEIS:

1. **Brute force:** generate every involution of length n ≤ 10 and test it directly for 4321 and 4231.
2. **Admissible Motzkin paths:** count paths of length ≤ 32 satisfying Definition 8.2, which by Theorem 8.3 are in bijection with the class.
3. **Continued fraction:** expand Corollary 8.19 exactly as a power series.

It then runs three numerical checks:

4. Evaluates F(0.3) from the series and from a 6000-level truncation of the continued fraction, and compares the two values.
5. Locates the real poles of F. After substituting x = s/(1 + s²), the continued fraction corresponds to a tridiagonal matrix, and a pole occurs where the matrix's count of negative eigenvalues changes (counted through LDLᵀ pivots, by Sylvester's law of inertia). Each pole is refined by bisection and compared with Guttmann's estimates recorded in the OEIS (1/x₁ ≈ 2.34824, 1/x₂ ≈ 2.1484).
6. Prints the number of negative eigenvalues as s approaches 1.

## Run it

```bash
pip install numpy
python3 verify_4321_4231.py
```

Checks 1–3 print `True` when they match the OEIS.

## Files

- `verify_4321_4231.py`: the checks above
- `formal/`: <what it contains>
- `output/`: <what it contains>

## Status

Not peer reviewed.

## Reference

M. Barnabei, N. Castronuovo, M. Silimbani, *Involutions avoiding 4321 and another pattern of length four*, arXiv:2609.39952.
