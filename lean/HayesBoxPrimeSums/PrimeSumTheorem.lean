/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesBoxPrimeSums.WidthCriterion
public import HayesCharacters.MomentClosure

@[expose] public section

namespace HayesBoxPrimeSums
open HayesCharacters HayesCharacters.MomentBounds

open BoxArithmetic

/-- Theorem 1.1.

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
-/
theorem prime_sums_in_residue_classes_and_hayes_boxes : ResidueClassPrimeSums ∧ HayesBoxPrimeSumsStatement :=
  residue_and_box_prime_sums_of_weil_le HayesCharacters.weilHayes_moment_bound

end HayesBoxPrimeSums
