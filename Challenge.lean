/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

/-!
# Main theorem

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

@[expose] public section

open Polynomial
open scoped BigOperators

namespace HayesCharacters

noncomputable section

variable (K : Type*) [Field K] [Fintype K]

abbrev Poly := Polynomial K
abbrev Residue (M : Poly K) := Poly K ⧸ Ideal.span {M}
abbrev DirichletChar (M : Poly K) := AddChar (Additive (Residue K M)ˣ) ℂ
abbrev HayesChar (M : Poly K) := AddChar (Additive (Residue K M)ˣ × K) ℂ

def monics (n : ℕ) : Finset (Poly K) := by
  classical
  exact Finset.univ.image (fun a : Fin n → K => X ^ n + ∑ i : Fin n, monomial i (a i))

def primes (j : ℕ) : Finset (Poly K) := by
  classical
  exact (monics K j).filter Irreducible

end

end HayesCharacters

namespace HayesBoxPrimeSums
open HayesCharacters

namespace BoxArithmetic

noncomputable section

open Polynomial UniqueFactorizationMonoid
open scoped Classical

/-- A polynomial quotient has one field-valued coordinate for every distinct prime factor. -/
noncomputable def factorIndices {K : Type*} [Field K] [DecidableEq K] (M : K[X]) : Type _ := by
  classical
  exact ↥((normalizedFactors M).toFinset)

noncomputable instance {K : Type*} [Field K] [DecidableEq K] (M : K[X]) : Fintype (factorIndices M) := by
  classical
  unfold factorIndices
  infer_instance

section

variable (K : Type*) [Field K] [Fintype K]

def PrimeOfDegree (j : ℕ) (P : HayesCharacters.Poly K) : Prop :=
  P.Monic ∧ Irreducible P ∧ P.natDegree = j

def BoxWitness (m n ell : ℕ) (M A : HayesCharacters.Poly K) : Prop :=
  ∃ P Q : HayesCharacters.Poly K, PrimeOfDegree K m P ∧ PrimeOfDegree K n Q ∧
    Ideal.Quotient.mk (Ideal.span {M}) (P + Q) = Ideal.Quotient.mk (Ideal.span {M}) A ∧
    ∀ i ≤ ell, (P + Q).coeff (n - i) = A.coeff (n - i)

end

abbrev TernaryField := ZMod 3

def modulusFactorCount (M : HayesCharacters.Poly TernaryField) : ℕ :=
  Fintype.card (factorIndices M)

/-- Every residue class modulo a monic polynomial of the stated width has an adjacent-degree sum. -/
def ResidueClassPrimeSums : Prop :=
  ∀ (M A : HayesCharacters.Poly TernaryField) (n : ℕ), M.Monic → 7 ≤ n →
    16 * 2 ^ modulusFactorCount M * n ^ 2 ≤ 3 ^ (n - M.natDegree) →
    ∃ P ∈ primes TernaryField (n - 1), ∃ Q ∈ primes TernaryField n, M ∣ (P + Q - A)

/-- A nonempty residue and top-coefficient box of the stated width has an adjacent-degree sum. -/
def HayesBoxPrimeSumsStatement : Prop :=
  ∀ (M A : HayesCharacters.Poly TernaryField) (n ell : ℕ), M.Monic → A.Monic → A.natDegree = n → 7 ≤ n →
    16 * 2 ^ modulusFactorCount M * n ^ 2 ≤ 3 ^ (n - M.natDegree - 2 * ell) →
    BoxWitness TernaryField (n - 1) n ell M A

end
end BoxArithmetic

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
theorem prime_sums_in_residue_classes_and_hayes_boxes : ResidueClassPrimeSums ∧ HayesBoxPrimeSumsStatement := by
  sorry

end HayesBoxPrimeSums
