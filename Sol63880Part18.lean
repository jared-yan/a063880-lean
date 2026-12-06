/-
Part 18: sign consequences of the Eq₅ balance over the rest set, in the
case `v₂(n) = 2`, `v₃(n) = 2`. The local differences
`D₅(r) = v₅(S r eᵣ) − v₅(U r eᵣ)` sum to `2`; a difference is positive
only for `r ≡ 1 (mod 5)` with `5 ∣ eᵣ + 1`, for `r ≡ 4 (mod 5)` with
`eᵣ` odd and `v₅(eᵣ) < v₅((eᵣ+1)/2)`, or for `r ≡ 2, 3 (mod 5)` with
`eᵣ ≡ 3 (mod 4)`; it is negative only for `r ≡ 4 (mod 5)` with `eᵣ`
odd and `v₅((eᵣ+1)/2) < v₅(eᵣ)`, or for `r ≡ 2, 3 (mod 5)` with
`eᵣ ≡ 2 (mod 4)`. Since the sum is `2 > 0`, a positive-type prime in
the rest set always exists. Imports the frozen, verified
`Sol63880Part17`.
-/
import Sol63880Part17

open OeisA63880

namespace Muse

/-- A positive `5`-adic difference forces the positive-type conditions. -/
theorem v5_diff_pos_imp {n r : ℕ} (hr : r ∈ n.primeFactors \ {2, 3})
    (hpos : 0 < (padicValNat 5 (S r (n.factorization r)) : ℤ)
      - (padicValNat 5 (U r (n.factorization r)) : ℤ)) :
    (r % 5 = 1 ∧ 5 ∣ n.factorization r + 1)
      ∨ (r % 5 = 4 ∧ (n.factorization r) % 2 = 1
          ∧ (padicValNat 5 (n.factorization r) : ℤ)
            < (padicValNat 5 ((n.factorization r + 1) / 2) : ℤ))
      ∨ ((r % 5 = 2 ∨ r % 5 = 3) ∧ (n.factorization r) % 4 = 3) := by
  obtain ⟨hrPF, -⟩ := Finset.mem_sdiff.mp hr
  have hrprime : r.Prime := (Nat.mem_primeFactors.mp hrPF).1
  have hmod : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 4
      ∨ (r % 5 = 2 ∨ r % 5 = 3) := by
    have hlt : r % 5 < 5 := Nat.mod_lt _ (by norm_num)
    omega
  rcases hmod with h0 | h1 | h4 | h23
  · rw [v5_diff_of_mod_zero hrprime h0] at hpos
    exact absurd hpos (by norm_num)
  · rw [v5_diff_of_mod_one hrprime h1] at hpos
    have hpos' : 0 < padicValNat 5 (n.factorization r + 1) := by
      exact_mod_cast hpos
    exact Or.inl ⟨h1, dvd_of_one_le_padicValNat hpos'⟩
  · by_cases he : (n.factorization r) % 2 = 0
    · rw [v5_diff_of_mod_four_even h4 he] at hpos
      exact absurd hpos (by norm_num)
    · have he1 : (n.factorization r) % 2 = 1 := by omega
      rw [v5_diff_of_mod_four_odd hrprime h4 he1] at hpos
      exact Or.inr (Or.inl ⟨h4, he1, by omega⟩)
  · rw [v5_diff_of_mod_two_three hrprime h23] at hpos
    by_cases hA : (n.factorization r + 1) % 4 = 0
    · exact Or.inr (Or.inr ⟨h23, by omega⟩)
    · rw [if_neg hA] at hpos
      by_cases hB : (n.factorization r) % 4 = 2
      · rw [if_pos hB] at hpos
        have hnn1 : (0 : ℤ) ≤ (padicValNat 5 (r ^ 2 + 1) : ℤ) :=
          Int.natCast_nonneg _
        have hnn2 : (0 : ℤ) ≤ (padicValNat 5 (n.factorization r / 2) : ℤ) :=
          Int.natCast_nonneg _
        omega
      · rw [if_neg hB] at hpos
        omega

/-- A negative `5`-adic difference forces the negative-type conditions. -/
theorem v5_diff_neg_imp {n r : ℕ} (hr : r ∈ n.primeFactors \ {2, 3})
    (hneg : (padicValNat 5 (S r (n.factorization r)) : ℤ)
      - (padicValNat 5 (U r (n.factorization r)) : ℤ) < 0) :
    (r % 5 = 4 ∧ (n.factorization r) % 2 = 1
        ∧ (padicValNat 5 ((n.factorization r + 1) / 2) : ℤ)
          < (padicValNat 5 (n.factorization r) : ℤ))
      ∨ ((r % 5 = 2 ∨ r % 5 = 3) ∧ (n.factorization r) % 4 = 2) := by
  obtain ⟨hrPF, -⟩ := Finset.mem_sdiff.mp hr
  have hrprime : r.Prime := (Nat.mem_primeFactors.mp hrPF).1
  have hmod : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 4
      ∨ (r % 5 = 2 ∨ r % 5 = 3) := by
    have hlt : r % 5 < 5 := Nat.mod_lt _ (by norm_num)
    omega
  rcases hmod with h0 | h1 | h4 | h23
  · rw [v5_diff_of_mod_zero hrprime h0] at hneg
    exact absurd hneg (by norm_num)
  · rw [v5_diff_of_mod_one hrprime h1] at hneg
    have hnn : (0 : ℤ) ≤ (padicValNat 5 (n.factorization r + 1) : ℤ) :=
      Int.natCast_nonneg _
    omega
  · by_cases he : (n.factorization r) % 2 = 0
    · rw [v5_diff_of_mod_four_even h4 he] at hneg
      exact absurd hneg (by norm_num)
    · have he1 : (n.factorization r) % 2 = 1 := by omega
      rw [v5_diff_of_mod_four_odd hrprime h4 he1] at hneg
      exact Or.inl ⟨h4, he1, by omega⟩
  · rw [v5_diff_of_mod_two_three hrprime h23] at hneg
    by_cases hB : (n.factorization r) % 4 = 2
    · exact Or.inr ⟨h23, hB⟩
    · rw [if_neg hB] at hneg
      by_cases hA : (n.factorization r + 1) % 4 = 0
      · rw [if_pos hA] at hneg
        have hnn1 : (0 : ℤ) ≤ (padicValNat 5 (r ^ 2 + 1) : ℤ) :=
          Int.natCast_nonneg _
        have hnn2 : (0 : ℤ)
            ≤ (padicValNat 5 ((n.factorization r + 1) / 4) : ℤ) :=
          Int.natCast_nonneg _
        omega
      · rw [if_neg hA] at hneg
        omega

/-- The balance `∑ D₅ = 2` forces a positive-type prime in the rest set. -/
theorem exists_v5_pos_type {n : ℕ} (hA : A n) (ha : n.factorization 2 = 2)
    (h3 : 3 ∈ n.primeFactors) (hb : n.factorization 3 = 2) :
    ∃ r ∈ n.primeFactors \ {2, 3},
      (r % 5 = 1 ∧ 5 ∣ n.factorization r + 1)
        ∨ (r % 5 = 4 ∧ (n.factorization r) % 2 = 1
            ∧ (padicValNat 5 (n.factorization r) : ℤ)
              < (padicValNat 5 ((n.factorization r + 1) / 2) : ℤ))
        ∨ ((r % 5 = 2 ∨ r % 5 = 3) ∧ (n.factorization r) % 4 = 3) := by
  by_contra hcon
  have hle : ∀ r ∈ n.primeFactors \ {2, 3},
      (padicValNat 5 (S r (n.factorization r)) : ℤ)
        - (padicValNat 5 (U r (n.factorization r)) : ℤ) ≤ 0 := by
    intro r hr
    by_contra hgt
    exact hcon ⟨r, hr, v5_diff_pos_imp hr (lt_of_not_ge hgt)⟩
  have hsumle : ∑ r ∈ n.primeFactors \ {2, 3},
      ((padicValNat 5 (S r (n.factorization r)) : ℤ)
        - (padicValNat 5 (U r (n.factorization r)) : ℤ)) ≤ 0 :=
    Finset.sum_nonpos hle
  have hbal := eq5_balance hA ha h3 hb
  omega

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
