# Sums of two primes of adjacent degrees in Hayes boxes

Ruiyi Zhang

This package formalizes a width criterion for a sum of two monic irreducibles of adjacent degrees over the ternary polynomial ring. The criterion covers both a prescribed residue class and a prescribed residue class with leading coefficients.

## Main theorem

Let $`M`$ be a monic polynomial over $`\mathbb F_3[t]`$. Write $`\omega(M)`$
for the number of distinct monic irreducible factors of $`M`$. All subtraction
in natural-number exponents and coefficient indices is truncated at zero.

For every polynomial $`A`$ and every natural number $`n \ge 7`$ with
$`16 \cdot 2^{\omega(M)} n^2 \le 3^{n-\deg M}`$, there are monic irreducible
polynomials $`P,Q`$ of degrees $`n-1,n`$ such that $`M \mid P+Q-A`$.

For every monic polynomial $`A`$ of degree $`n`$ and all natural numbers
$`n \ge 7`$ and $`\ell`$ with
$`16 \cdot 2^{\omega(M)} n^2 \le 3^{n-\deg M-2\ell}`$, there are monic
irreducible polynomials $`P,Q`$ of degrees $`n-1,n`$ such that
$`M \mid P+Q-A`$ and the coefficient of $`t^{n-i}`$ in $`P+Q`$ equals
that in $`A`$ for every natural number $`i \le \ell`$.

Both parts include $`M=1`$, with $`\omega(1)=0`$.

The Lean declaration is `HayesBoxPrimeSums.prime_sums_in_residue_classes_and_hayes_boxes : ResidueClassPrimeSums ∧ HayesBoxPrimeSumsStatement`.
`Challenge.lean` states it using only Mathlib.
`Solution.lean` imports the proof and the companion Weil–Hayes moment bound.

## Build

```sh
lake -R -Kstrict=true build Solution SolutionAxioms
lake -R build Challenge
lake env leanchecker Solution
lake comparator
```
