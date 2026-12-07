/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import HayesBoxPrimeSums.WidthStatements
public import HayesCharacters.WeilHayesF3Le

@[expose] public section

open Polynomial
open scoped BigOperators
namespace HayesBoxPrimeSums.BoxArithmetic
open HayesCharacters HayesCharacters.MomentBounds
noncomputable section

private theorem full_of_weil (hW : WeilHayesF3Le) : FullBoxHayesWeilLe TernaryField := by
  intro M hM ell χ hχ
  obtain ⟨r, hl, hr, hc⟩ := hW M hM ell χ hχ
  refine ⟨r, hl.trans (Nat.sub_le _ _), ?_, hc⟩
  simpa using hr

private theorem ordinary_prime_bound (hW : WeilHayesF3Le)
    {M : HayesCharacters.Poly TernaryField} (hM : M.Monic) {j : ℕ} (hj : 0 < j)
    (χ : DirichletChar TernaryField M) (hχ : χ ≠ 1) :
    ‖(j : ℂ) * ∑ P ∈ primes TernaryField j, hayesValue TernaryField (toHayes TernaryField χ) P‖ ≤
      ((M.natDegree : ℝ) + 2) * Real.sqrt (Fintype.card TernaryField) ^ j := by
  classical
  let proj : BoxClass TernaryField M 0 →+ FiniteClass TernaryField M :=
    { toFun := fun x => Additive.ofMul x.toMul.1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ψ : FullBoxChar TernaryField M 0 := χ.compAddMonoidHom proj
  have hψ : ψ ≠ 1 := by
    intro h
    apply hχ
    ext a
    exact congrArg (fun f : FullBoxChar TernaryField M 0 =>
      f (Additive.ofMul (a.toMul, 1))) h
  have hv (P : HayesCharacters.Poly TernaryField) (hP : P ∈ primes TernaryField j) :
      fullBoxValue TernaryField ψ P = hayesValue TernaryField (toHayes TernaryField χ) P := by
    unfold fullBoxValue hayesValue
    dsimp only
    rw [dite_eq_left (HayesCharacters.ArithmeticEuler.mem_primes_iff.mp hP).1]
    split <;> rfl
  have hsum := Finset.sum_congr rfl (fun P hP => hv P hP)
  have hb := weighted_fullBoxPrime_bound_le (full_of_weil hW) hM hj ψ hψ
  rw [hsum] at hb
  simpa using hb

private theorem convert_budget {q H c holes : ℝ} {j : ℕ} (hq : 0 < q) (hH : 0 < H)
    (h : holes / H ≤ H * (c * Real.sqrt q ^ j / (q ^ j / 2)) ^ 2) :
    holes ≤ 4 * H ^ 2 * c ^ 2 / q ^ j := by
  have hs : (Real.sqrt q ^ j) ^ 2 = q ^ j := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hq.le]
  apply (div_le_iff₀ hH).mp at h
  have he : H * (c * Real.sqrt q ^ j / (q ^ j / 2)) ^ 2 * H =
      4 * H ^ 2 * c ^ 2 / q ^ j := by
    rw [div_pow, mul_pow, hs]
    field_simp
    <;> ring
  exact h.trans_eq he

set_option backward.isDefEq.respectTransparency false in
private theorem box_of_weil_budget (M A : HayesCharacters.Poly TernaryField) {m n ell : ℕ}
    (hM : M.Monic) (hAm : A.Monic) (hAd : A.natDegree = n)
    (hm : 0 < m) (hd : M.natDegree < m) (hmn : m < n) (hell : ell ≤ n)
    [Fintype (FiniteClass TernaryField M)] [Fintype (BoxClass TernaryField M ell)]
    (hW : WeilHayesF3Le)
    (budget :
      4 * BoxUnitCount M ^ 2 * ((M.natDegree : ℝ) + 2)^2 / (Fintype.card TernaryField : ℝ)^m +
      4 * (BoxUnitCount M * (Fintype.card TernaryField : ℝ)^ell) ^ 2 *
        (((M.natDegree + ell : ℕ) : ℝ) + 2)^2 / (Fintype.card TernaryField : ℝ)^n <
      (boxAdmissible M A).card) : BoxWitness TernaryField m n ell M A := by
  classical
  let q : ℝ := Fintype.card TernaryField
  let H : ℝ := BoxUnitCount M
  let H' : ℝ := Fintype.card (BoxClass TernaryField M ell)
  have hq : 0 < q := by dsimp [q]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hH' : 0 < H' := by dsimp [H']; positivity
  have hnhd : M.natDegree < n := hd.trans hmn
  have hn : 0 < n := hm.trans hmn
  have hprod : H' = H * q^ell := by
    letI : Finite (FiniteClass TernaryField M × Top TernaryField ell) :=
      Finite.of_equiv (BoxClass TernaryField M ell) (Equiv.refl _)
    letI : Finite (Top TernaryField ell) := Finite.of_injective
      (fun x : Top TernaryField ell => (0, x) : Top TernaryField ell → FiniteClass TernaryField M × Top TernaryField ell)
      (fun _ _ h => congrArg Prod.snd h)
    letI : Fintype (Top TernaryField ell) := Fintype.ofFinite _
    have he : BoxClass TernaryField M ell ≃ FiniteClass TernaryField M × Top TernaryField ell := Equiv.refl _
    dsimp [H', H, q]
    rw [Fintype.card_congr he, Fintype.card_prod, Nat.cast_mul,
      ← Nat.card_eq_fintype_card (α := Top TernaryField ell), top_card, Nat.cast_pow]
  have hshort := finite_holes_fraction TernaryField M hM m hd
    (L := q^m / 2) (B := ((M.natDegree : ℝ) + 2) * Real.sqrt q ^ m)
    (by positivity) (by positivity)
    (HayesBoxPrimeSums.ArithmeticEuler.half_pow_le_degree_mul_primes_card m hm)
    (ordinary_prime_bound hW hM hm)
  have hlong := box_holes_fraction TernaryField M ell n hM hnhd
    (L := q^n / 2) (B := (((M.natDegree + ell : ℕ) : ℝ) + 2) * Real.sqrt q ^ n)
    (by positivity) (by positivity)
    (HayesBoxPrimeSums.ArithmeticEuler.half_pow_le_degree_mul_primes_card n hn)
    (weighted_fullBoxPrime_bound_le (full_of_weil hW) hM hn)
  have hshort' := convert_budget hq hH hshort
  have hlong' := convert_budget hq hH' hlong
  rw [hprod] at hlong'
  let D := boxAdmissible M A
  let S := Finset.univ.filter (fun u : FiniteClass TernaryField M => finitePrimeCount TernaryField M m u = 0)
  let T := Finset.univ.filter (fun u : BoxClass TernaryField M ell => fullBoxPrimeCount TernaryField M ell n u = 0)
  have hbudget : S.card + T.card < D.card := by
    exact_mod_cast (show (S.card : ℝ) + (T.card : ℝ) < (D.card : ℝ) from
      (add_le_add hshort' hlong').trans_lt budget)
  apply box_of_few_holes TernaryField m n ell M A hmn hell hAm hAd D S T
  · intro u hu
    exact (Finset.mem_filter.mp hu).2
  · intro u hu
    have hcnt : finitePrimeCount TernaryField M m u ≠ 0 := by
      intro hz
      apply hu
      change (u : FiniteClass TernaryField M) ∈ S
      exact (@Finset.mem_filter (FiniteClass TernaryField M) (fun v => finitePrimeCount TernaryField M m v = 0)
        (fun _ => inferInstance) Finset.univ u).mpr ⟨Finset.mem_univ _, hz⟩
    obtain ⟨P, hP⟩ := Finset.card_ne_zero.mp hcnt
    obtain ⟨hp, hr⟩ := Finset.mem_filter.mp hP
    obtain ⟨hmP, hdP, hiP⟩ := HayesCharacters.ArithmeticEuler.mem_primes_iff.mp hp
    exact ⟨P, ⟨hmP, hiP, hdP⟩, hr⟩
  · intro u hu
    have hcnt : fullBoxPrimeCount TernaryField M ell n u ≠ 0 := by
      intro hz
      apply hu
      change (u : BoxClass TernaryField M ell) ∈ T
      exact (@Finset.mem_filter (BoxClass TernaryField M ell) (fun v => fullBoxPrimeCount TernaryField M ell n v = 0)
        (fun _ => inferInstance) Finset.univ u).mpr ⟨Finset.mem_univ _, hz⟩
    unfold fullBoxPrimeCount at hcnt
    obtain ⟨Q, hQ⟩ := Finset.card_ne_zero.mp hcnt
    simp only [Finset.mem_filter] at hQ
    obtain ⟨hqP, hr, hQm, ht⟩ := hQ
    obtain ⟨_, hdQ, hiQ⟩ := HayesCharacters.ArithmeticEuler.mem_primes_iff.mp hqP
    exact ⟨Q, hQm, hiQ, hdQ, hr, ht⟩
  · exact hbudget


private theorem local_budget (M A : HayesCharacters.Poly TernaryField) (hM : M.Monic)
    [Fintype (FiniteClass TernaryField M)] :
    Fintype.card (FiniteClass TernaryField M) ≤ 2 ^ modulusFactorCount M * (boxAdmissible M A).card := by
  classical
  have eqCard (B : HayesCharacters.Poly TernaryField) :
      (boxAdmissible M B).card =
        Nat.card {u : (AdjoinRoot M)ˣ // IsUnit (AdjoinRoot.mk M B - u.val)} := by
    let e : {u : FiniteClass TernaryField M // u ∈ boxAdmissible M B} ≃
        {u : (AdjoinRoot M)ˣ // IsUnit (AdjoinRoot.mk M B - u.val)} :=
      { toFun := fun u => ⟨u.val.toMul, (Finset.mem_filter.mp u.property).2⟩
        invFun := fun u => ⟨Additive.ofMul u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hz : (boxAdmissible M 0).card = Fintype.card (FiniteClass TernaryField M) := by
    unfold boxAdmissible
    rw [Finset.filter_true_of_mem]
    · exact Finset.card_univ
    · intro u _
      rw [map_zero, zero_sub]
      exact u.toMul.isUnit.neg
  rw [← hz, eqCard, eqCard, polynomial_crt_unit_split_count_explicit M 0 hM.ne_zero,
    polynomial_crt_unit_split_count_explicit M A hM.ne_zero]
  unfold modulusFactorCount
  simp only [map_zero, ite_true, ZMod.card]
  have htwo : 2 ^ Fintype.card (factorIndices M) = ∏ _i : factorIndices M, (2 : ℕ) := by
    rw [Finset.prod_const, Finset.card_univ]
  rw [htwo, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  intro i _
  have hi : factorPoly M i ∈ UniqueFactorizationMonoid.normalizedFactors M := by
    exact Multiset.mem_toFinset.mp i.property
  have hir : Irreducible (factorPoly M i) :=
    UniqueFactorizationMonoid.irreducible_of_normalized_factor _ hi
  have hdeg : 0 < (factorPoly M i).natDegree := hir.natDegree_pos
  have hp : 3 ≤ 3 ^ (factorPoly M i).natDegree :=
    calc
      3 = 3 ^ (1 : ℕ) := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hdeg
  rw [mul_left_comm 2]
  apply Nat.mul_le_mul_left
  split <;> omega

private theorem width_data {w n d ell : ℕ} (hn : 7 ≤ n)
    (hw : 16 * 2 ^ w * n ^ 2 ≤ 3 ^ (n - d - 2 * ell)) :
    7 ≤ n - d - 2 * ell := by
  by_contra! h
  have hp : 3 ^ (n - d - 2 * ell) ≤ 3 ^ 6 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 1 ≤ 2 ^ w := Nat.succ_le_of_lt (pow_pos (by decide) _)
  have hn2 : 7 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn _
  have hlo : 16 * 1 * 7 ^ 2 ≤ 16 * 2 ^ w * n ^ 2 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) hn2
  norm_num at hlo hp
  omega

private theorem real_budget {n d ell w : ℕ} {H D : ℝ}
    (hgap : 7 ≤ n - d - 2 * ell)
    (hH : 0 < H) (hupper : H ≤ 3 ^ d)
    (hlocal : H ≤ 2 ^ w * D)
    (hw : (16 : ℝ) * 2 ^ w * (n : ℝ) ^ 2 ≤ 3 ^ (n - d - 2 * ell)) :
    4 * H ^ 2 * ((d : ℝ) + 2) ^ 2 / 3 ^ (n - 1) +
      4 * (H * 3 ^ ell) ^ 2 * ((d : ℝ) + (ell : ℝ) + 2) ^ 2 / 3 ^ n < D := by
  let G : ℝ := 3 ^ (n - d - 2 * ell)
  have hG : 0 < G := by dsimp [G]; positivity
  have hpow : (3 : ℝ) ^ n = 3 ^ d * (3 ^ ell) ^ 2 * G := by
    rw [← pow_mul, ← pow_add]
    dsimp [G]
    rw [← pow_add]
    congr 1
    omega
  have hn : n ≠ 0 := by omega
  have hprev : (3 : ℝ) ^ (n - 1) * 3 = 3 ^ n := by
    rw [← pow_succ]
    congr 1
    omega
  have hscale : H * ((3 : ℝ) ^ ell) ^ 2 * G ≤ 3 ^ n := by
    rw [hpow]
    gcongr
  have hs : (1 : ℝ) ≤ (3 ^ ell) ^ 2 := by
    have h1 : (1 : ℝ) ≤ 3 ^ ell := one_le_pow₀ (by norm_num)
    exact one_le_pow₀ h1
  have hshort : 4 * H ^ 2 * ((d : ℝ) + 2) ^ 2 / 3 ^ (n - 1) ≤
      12 * H * ((d : ℝ) + 2) ^ 2 / G := by
    have hscale' : H * G ≤ 3 ^ (n - 1) * 3 := by
      rw [hprev]
      calc
        H * G ≤ H * ((3 : ℝ) ^ ell) ^ 2 * G := by
          have h := mul_le_mul_of_nonneg_left hs hH.le
          simpa using mul_le_mul_of_nonneg_right h hG.le
        _ ≤ _ := hscale
    apply (div_le_div_iff₀ (by positivity) hG).mpr
    have h := mul_le_mul_of_nonneg_left hscale' (show 0 ≤ 4 * H * ((d : ℝ) + 2) ^ 2 by positivity)
    convert h using 1 <;> ring
  have hlong : 4 * (H * 3 ^ ell) ^ 2 *
      ((d : ℝ) + (ell : ℝ) + 2) ^ 2 / 3 ^ n ≤
      4 * H * ((d : ℝ) + (ell : ℝ) + 2) ^ 2 / G := by
    apply (div_le_div_iff₀ (by positivity) hG).mpr
    have h := mul_le_mul_of_nonneg_left hscale
      (show 0 ≤ 4 * H * ((d : ℝ) + (ell : ℝ) + 2) ^ 2 by positivity)
    convert h using 1 <;> ring
  have hd : (d : ℝ) + (ell : ℝ) + 2 < n := by
    exact_mod_cast (show d + ell + 2 < n by omega)
  have ha : (d : ℝ) + 2 < n := by linarith [Nat.cast_nonneg (α := ℝ) ell]
  have hsmall : 12 * ((d : ℝ) + 2) ^ 2 + 4 * ((d : ℝ) + (ell : ℝ) + 2) ^ 2 <
      16 * (n : ℝ) ^ 2 := by
    have hn0 : 0 ≤ (n : ℝ) := by positivity
    have hd0 : 0 ≤ (d : ℝ) := by positivity
    have he0 : 0 ≤ (ell : ℝ) := by positivity
    have h1 := sq_lt_sq' (by linarith : -(n : ℝ) < (d : ℝ) + 2) ha
    have h2 := sq_lt_sq' (by linarith : -(n : ℝ) < (d : ℝ) + (ell : ℝ) + 2) hd
    linarith
  have hw' : 16 * (n : ℝ) ^ 2 ≤ G / 2 ^ w := by
    apply (le_div_iff₀ (by positivity)).mpr
    simpa [G, mul_comm, mul_left_comm, mul_assoc] using hw
  calc
    _ ≤ 12 * H * ((d : ℝ) + 2) ^ 2 / G +
        4 * H * ((d : ℝ) + (ell : ℝ) + 2) ^ 2 / G := add_le_add hshort hlong
    _ = (12 * ((d : ℝ) + 2) ^ 2 + 4 * ((d : ℝ) + (ell : ℝ) + 2) ^ 2) * H / G := by
      rw [← add_div]
      congr 1
      ring
    _ < 16 * (n : ℝ) ^ 2 * H / G := by gcongr
    _ ≤ D := (div_le_iff₀ hG).mpr (by
      have h := mul_le_mul hw' hlocal hH.le (by positivity)
      have hz : (G / 2 ^ w * (2 ^ w * D) : ℝ) = D * G := by
        field_simp
        <;> ring
      exact h.trans_eq hz)

theorem box_prime_sums_of_weil_le (hW : WeilHayesF3Le) : HayesBoxPrimeSumsStatement := by
  classical
  intro M A n ell hM hAm hAd hn hw
  have hgap := width_data hn hw
  letI : Finite (Residue TernaryField M) := Finite.of_injective
    (AdjoinRoot.powerBasisAux' hM).equivFun (AdjoinRoot.powerBasisAux' hM).equivFun.injective
  letI : Fintype (FiniteClass TernaryField M) := Fintype.ofFinite _
  let htr : ((X : HayesCharacters.Poly TernaryField) ^ (ell + 1)).Monic := monic_X_pow _
  letI : Finite (Truncated TernaryField ell) := Finite.of_injective
    (AdjoinRoot.powerBasisAux' htr).equivFun (AdjoinRoot.powerBasisAux' htr).equivFun.injective
  letI : Fintype (BoxClass TernaryField M ell) := Fintype.ofFinite _
  refine box_of_weil_budget M A hM hAm hAd (by omega) (by omega) (by omega)
    (by omega) hW ?_
  have hcard := Nat.card_le_card_of_injective
    (fun u : FiniteClass TernaryField M => u.toMul.val)
    (fun _ _ h => show Additive.toMul _ = Additive.toMul _ from Units.ext h)
  rw [show Nat.card (Residue TernaryField M) = _ from residue_card M hM.ne_zero,
    Nat.card_eq_fintype_card] at hcard
  have hupper : BoxUnitCount M ≤ (Fintype.card TernaryField : ℝ) ^ M.natDegree := by
    exact_mod_cast hcard
  have hlocal : (BoxUnitCount M : ℝ) ≤ (2 : ℝ) ^ modulusFactorCount M *
      ((boxAdmissible M A).card : ℝ) := by
    exact_mod_cast local_budget M A hM
  have hpos : 0 < BoxUnitCount M := by
    unfold BoxUnitCount
    positivity
  simp only [ZMod.card, Nat.cast_ofNat, Nat.cast_add] at hupper ⊢
  apply real_budget hgap hpos hupper hlocal
  exact_mod_cast hw

theorem residue_class_prime_sums_of_weil_le (hW : WeilHayesF3Le) : ResidueClassPrimeSums := by
  intro M A n hM hn hw
  have hw' : 16 * 2 ^ modulusFactorCount M * n ^ 2 ≤
      3 ^ (n - M.natDegree - 2 * 0) := by simpa using hw
  have hgap := width_data hn hw'
  let p : HayesCharacters.Poly TernaryField := X ^ n
  let R := (A - p) %ₘ M
  have hdR : R.natDegree < n := by
    by_cases hM1 : M = 1
    · simp [R, hM1, show 0 < n by omega]
    · exact (natDegree_modByMonic_lt _ hM hM1).trans (by omega)
  let B := p + R
  have hB : B.Monic := by
    apply monic_X_pow_add
    exact (degree_le_natDegree).trans_lt (WithBot.coe_lt_coe.mpr hdR)
  have hBd : B.natDegree = n := by
    rw [show B = X ^ n + R by rfl,
      natDegree_add_eq_left_of_natDegree_lt (by simpa using hdR), natDegree_X_pow]
  have hBA : modResidue TernaryField M B = modResidue TernaryField M A := by
    have he := congrArg (modResidue TernaryField M) (modByMonic_add_div (A - p) M)
    have hz : modResidue TernaryField M M = 0 := by
      change Ideal.Quotient.mk (Ideal.span {M}) M = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    simp only [map_add, map_mul, map_sub, hz, mul_zero, zero_mul, add_zero] at he
    change modResidue TernaryField M (p + R) = _
    rw [map_add, show modResidue TernaryField M R = _ from he]
    abel
  obtain ⟨P, Q, hP, hQ, hres, _⟩ := box_prime_sums_of_weil_le hW M B n 0 hM hB hBd hn hw'
  refine ⟨P, HayesCharacters.ArithmeticEuler.mem_primes_iff.mpr ⟨hP.1, hP.2.2, hP.2.1⟩,
    Q, HayesCharacters.ArithmeticEuler.mem_primes_iff.mpr ⟨hQ.1, hQ.2.2, hQ.2.1⟩, ?_⟩
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub]
  exact sub_eq_zero.mpr (hres.trans hBA)

theorem residue_and_box_prime_sums_of_weil_le : WeilHayesF3Le → ResidueClassPrimeSums ∧ HayesBoxPrimeSumsStatement :=
  fun hW => ⟨residue_class_prime_sums_of_weil_le hW, box_prime_sums_of_weil_le hW⟩

#check residue_and_box_prime_sums_of_weil_le
#print axioms residue_and_box_prime_sums_of_weil_le
theorem box_prime_sums_of_weil (h : WeilHayesF3) : HayesBoxPrimeSumsStatement :=
  box_prime_sums_of_weil_le h.toLe

theorem residue_class_prime_sums_of_weil (h : WeilHayesF3) : ResidueClassPrimeSums :=
  residue_class_prime_sums_of_weil_le h.toLe

theorem residue_and_box_prime_sums_of_weil (h : WeilHayesF3) : ResidueClassPrimeSums ∧ HayesBoxPrimeSumsStatement :=
  residue_and_box_prime_sums_of_weil_le h.toLe

end
end HayesBoxPrimeSums.BoxArithmetic
