# Sums of two primes of adjacent degrees in Hayes boxes

Ruiyi Zhang

DOI: [10.5281/zenodo.24946034](https://doi.org/10.5281/zenodo.24946034)  
Lean (Palomar): [PALOMAR-2026-12-08-000019](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000019), verified at commit
[`94dcfc9acd9ca19e817b1d7812415a414cf5e389`](https://github.com/ryzfsu/hayes-box-prime-sums-adjacent-degrees/tree/94dcfc9acd9ca19e817b1d7812415a414cf5e389) of the `palomar` branch
(its Lean files are identical to [`lean/`](lean/) on `main`)

Over the field with three elements, a sum of two monic primes of degrees $`n-1`$ and $`n`$ can be found in every sufficiently wide residue class, and even with prescribed coefficients just below the leading one. The proof shows that few classes are missed by primes of a given degree and that pairs of units with the required sum outnumber them. The theorem has been checked in Lean 4.

**Background.** Effinger and Hayes treat additive problems over polynomial rings. Bender and Pollack (arXiv:0912.1702, Theorem 1.1) count representations of an individual monic target as a sum of monic irreducibles of degrees n-1 and n when the odd field size grows with n fixed. This work fixes the field with three elements and asks for one representation in every sufficiently wide Hayes box, that is, with a prescribed residue modulo M and prescribed coefficients just below the leading one. The character-sum input is the known square-root bound for Hayes characters (Weil, as observed by Rhin; stated by Gorodetsky), used here in the form proved elementarily in the companion paper (doi:10.5281/zenodo.24936052).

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

## Lean

The Palomar registry entry [PALOMAR-2026-12-08-000019](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000019) registers commit 94dcfc9acd9ca19e817b1d7812415a414cf5e389 of the `palomar` branch.

The [Lean package](lean/) includes the challenge statement, solution and build instructions. Theorem 1.1 is `HayesBoxPrimeSums.prime_sums_in_residue_classes_and_hayes_boxes`. Its axioms are `propext`, `Classical.choice` and `Quot.sound`.

The package includes the formalized character bound from R. Zhang, *An elementary proof of a square-root bound for Hayes characters*, preprint (2026), [doi:10.5281/zenodo.24936052](https://doi.org/10.5281/zenodo.24936052).

## Citation

Ruiyi Zhang, *Sums of two primes of adjacent degrees in Hayes boxes*, 2026. Preprint, Zenodo. https://doi.org/10.5281/zenodo.24946034

```bibtex
@misc{zhang2026hayesbox,
  author = {Zhang, Ruiyi},
  title = {Sums of two primes of adjacent degrees in Hayes boxes},
  year = {2026},
  publisher = {Zenodo},
  note = {Preprint},
  doi = {10.5281/zenodo.24946034},
  url = {https://doi.org/10.5281/zenodo.24946034}
}
```

## License

The paper is licensed under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The Lean code is licensed under [Apache-2.0](LICENSES/Apache-2.0.txt).
