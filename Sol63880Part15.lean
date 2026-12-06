/-
Part 15: the Eq3 balance over the rest set and its sign consequences, in the
case `v₂(n) = 2`, `v₃(n) = 2`. The local differences
`v₃(S r eᵣ) − v₃(U r eᵣ)` sum to `0`; a difference is positive only for
`r ≡ 1 (mod 3)` with `3 ∣ eᵣ + 1`, or `r ≡ 2 (mod 3)` with `eᵣ` odd and
`eᵣ ≡ 2 (mod 3)`; it is negative only for `r ≡ 2 (mod 3)` with `eᵣ` odd and
`3 ∣ eᵣ`. Hence negative-type and positive-type primes occur together.
Imports the frozen, verified `Sol63880Part14`.
-/
import Sol63880Part14

open OeisA63880

namespace Muse

/-- The `3`-adic differences balance to `0` over the rest set. -/
theorem eq3_balance {n : ℕ} (hA : A n) (ha : n.factorization 2 = 2)
    (h3 : 3 ∈ n.primeFactors) (hb : n.factorization 3 = 2) :
    ∑ r ∈ n.primeFactors \ {2, 3},
        ((padicValNat 3 (S r (n.factorization r)) : ℤ)
          - (padicValNat 3 (U r (n.factorization r)) : ℤ)) = 0 := by
  have h := eq3_rest hA ha h3 hb
  have hcast : ((∑ r ∈ n.primeFactors \ {2, 3},
        padicValNat 3 (S r (n.factorization r)) : ℕ) : ℤ)
      = ((∑ r ∈ n.primeFactors \ {2, 3},
        padicValNat 3 (U r (n.factorization r)) : ℕ) : ℤ) := by
    exact_mod_cast h
  rw [Nat.cast_sum, Nat.cast_sum] at hcast
  rw [Finset.sum_sub_distrib]
  linarith [hcast]

/-- A positive local difference forces the positive-type conditions. -/
theorem v3_diff_pos_imp {n r : ℕ} (hr : r ∈ n.primeFactors \ {2, 3})
    (hpos : 0 < (padicValNat 3 (S r (n.factorization r)) : ℤ)
      - (padicValNat 3 (U r (n.factorization r)) : ℤ)) :
    (r % 3 = 1 ∧ 3 ∣ n.factorization r + 1)
      ∨ (r % 3 = 2 ∧ (n.factorization r) % 2 = 1 ∧ (n.factorization r) % 3 = 2) := by
  obtain ⟨hrPF, hr23⟩ := Finset.mem_sdiff.mp hr
  have hrprime : r.Prime := (Nat.mem_primeFactors.mp hrPF).1
  have hr3 : r ≠ 3 := by
    have h23 : r ∉ ({2, 3} : Finset ℕ) := hr23
    simp only [Finset.mem_insert, Finset.mem_singleton] at h23
    push Not at h23
    exact h23.2
  have hmod : r % 3 = 1 ∨ r % 3 = 2 := by
    have hlt : r % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hne : r % 3 ≠ 0 := by
      intro h0
      have hdvd : 3 ∣ r := by omega
      rcases hrprime.eq_one_or_self_of_dvd 3 hdvd with h | h
      · norm_num at h
      · exact hr3 h.symm
    omega
  rcases hmod with hm | hm
  · rw [v3_diff_of_mod_one hrprime hm] at hpos
    refine Or.inl ⟨hm, ?_⟩
    have hpos' : 0 < padicValNat 3 (n.factorization r + 1) := by exact_mod_cast hpos
    exact dvd_of_one_le_padicValNat hpos'
  · by_cases he : (n.factorization r) % 2 = 0
    · rw [v3_diff_of_mod_two_even hm he] at hpos
      exact absurd hpos (by norm_num)
    · have he1 : (n.factorization r) % 2 = 1 := by omega
      rw [v3_diff_of_mod_two_odd hrprime hm he1] at hpos
      refine Or.inr ⟨hm, he1, ?_⟩
      have h1 : (0 : ℤ) < (padicValNat 3 ((n.factorization r + 1) / 2) : ℤ) := by
        have hnn : (0 : ℤ) ≤ (padicValNat 3 (n.factorization r) : ℤ) :=
          Int.natCast_nonneg _
        omega
      have h1' : 0 < padicValNat 3 ((n.factorization r + 1) / 2) := by
        exact_mod_cast h1
      have hdvd : 3 ∣ (n.factorization r + 1) / 2 :=
        dvd_of_one_le_padicValNat h1'
      omega

/-- A negative local difference forces the negative-type conditions. -/
theorem v3_diff_neg_imp {n r : ℕ} (hr : r ∈ n.primeFactors \ {2, 3})
    (hneg : (padicValNat 3 (S r (n.factorization r)) : ℤ)
      - (padicValNat 3 (U r (n.factorization r)) : ℤ) < 0) :
    r % 3 = 2 ∧ (n.factorization r) % 2 = 1 ∧ 3 ∣ n.factorization r := by
  obtain ⟨hrPF, hr23⟩ := Finset.mem_sdiff.mp hr
  have hrprime : r.Prime := (Nat.mem_primeFactors.mp hrPF).1
  have hr3 : r ≠ 3 := by
    have h23 : r ∉ ({2, 3} : Finset ℕ) := hr23
    simp only [Finset.mem_insert, Finset.mem_singleton] at h23
    push Not at h23
    exact h23.2
  have hmod : r % 3 = 1 ∨ r % 3 = 2 := by
    have hlt : r % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hne : r % 3 ≠ 0 := by
      intro h0
      have hdvd : 3 ∣ r := by omega
      rcases hrprime.eq_one_or_self_of_dvd 3 hdvd with h | h
      · norm_num at h
      · exact hr3 h.symm
    omega
  rcases hmod with hm | hm
  · rw [v3_diff_of_mod_one hrprime hm] at hneg
    have hnn : (0 : ℤ) ≤ (padicValNat 3 (n.factorization r + 1) : ℤ) :=
      Int.natCast_nonneg _
    omega
  · by_cases he : (n.factorization r) % 2 = 0
    · rw [v3_diff_of_mod_two_even hm he] at hneg
      exact absurd hneg (by norm_num)
    · have he1 : (n.factorization r) % 2 = 1 := by omega
      rw [v3_diff_of_mod_two_odd hrprime hm he1] at hneg
      refine ⟨hm, he1, ?_⟩
      have h1 : (0 : ℤ) < (padicValNat 3 (n.factorization r) : ℤ) := by
        have hnn : (0 : ℤ) ≤ (padicValNat 3 ((n.factorization r + 1) / 2) : ℤ) :=
          Int.natCast_nonneg _
        omega
      have h1' : 0 < padicValNat 3 (n.factorization r) := by exact_mod_cast h1
      exact dvd_of_one_le_padicValNat h1'

/-- Transfer, negative to positive: a negative-type prime in the rest set
forces a positive-type prime there. -/
theorem v3_transfer_neg_to_pos {n : ℕ} (hA : A n) (ha : n.factorization 2 = 2)
    (h3 : 3 ∈ n.primeFactors) (hb : n.factorization 3 = 2) {r : ℕ}
    (hr : r ∈ n.primeFactors \ {2, 3}) (hm : r % 3 = 2)
    (he : (n.factorization r) % 2 = 1) (hdvd : 3 ∣ n.factorization r) :
    ∃ r' ∈ n.primeFactors \ {2, 3},
      (r' % 3 = 1 ∧ 3 ∣ n.factorization r' + 1)
        ∨ (r' % 3 = 2 ∧ (n.factorization r') % 2 = 1
          ∧ (n.factorization r') % 3 = 2) := by
  obtain ⟨hrPF, -⟩ := Finset.mem_sdiff.mp hr
  have hrprime : r.Prime := (Nat.mem_primeFactors.mp hrPF).1
  have he0 : 0 < n.factorization r := factorization_pos_of_mem hA.1.ne' hrPF
  have hDr : (padicValNat 3 (S r (n.factorization r)) : ℤ)
      - (padicValNat 3 (U r (n.factorization r)) : ℤ) ≤ -1 := by
    rw [v3_diff_of_mod_two_odd hrprime hm he]
    have hv1 : padicValNat 3 ((n.factorization r + 1) / 2) = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      omega
    have hv2 : 1 ≤ padicValNat 3 (n.factorization r) := by
      haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact one_le_padicValNat_of_dvd (by omega) hdvd
    have hv2' : (1 : ℤ) ≤ (padicValNat 3 (n.factorization r) : ℤ) := by
      exact_mod_cast hv2
    rw [hv1]
    simp only [Nat.cast_zero]
    omega
  by_contra hcon
  have hle : ∀ r' ∈ n.primeFactors \ {2, 3},
      (padicValNat 3 (S r' (n.factorization r')) : ℤ)
        - (padicValNat 3 (U r' (n.factorization r')) : ℤ) ≤ 0 := by
    intro r' hr'
    by_contra hgt
    have hpos : 0 < (padicValNat 3 (S r' (n.factorization r')) : ℤ)
        - (padicValNat 3 (U r' (n.factorization r')) : ℤ) := by
      exact lt_of_not_ge hgt
    exact hcon ⟨r', hr', v3_diff_pos_imp hr' hpos⟩
  have hsumle : ∑ r' ∈ (n.primeFactors \ {2, 3}).erase r,
      ((padicValNat 3 (S r' (n.factorization r')) : ℤ)
        - (padicValNat 3 (U r' (n.factorization r')) : ℤ)) ≤ 0 :=
    Finset.sum_nonpos (fun r' hr' => hle r' (Finset.mem_of_mem_erase hr'))
  have hsplit := Finset.add_sum_erase (n.primeFactors \ {2, 3})
    (fun r' => (padicValNat 3 (S r' (n.factorization r')) : ℤ)
      - (padicValNat 3 (U r' (n.factorization r')) : ℤ)) hr
  have hbal := eq3_balance hA ha h3 hb
  omega

/-- Transfer, positive to negative: a positive-type prime in the rest set
forces a negative-type prime there. -/
theorem v3_transfer_pos_to_neg {n : ℕ} (hA : A n) (ha : n.factorization 2 = 2)
    (h3 : 3 ∈ n.primeFactors) (hb : n.factorization 3 = 2) {r : ℕ}
    (hr : r ∈ n.primeFactors \ {2, 3})
    (hpos : (r % 3 = 1 ∧ 3 ∣ n.factorization r + 1)
      ∨ (r % 3 = 2 ∧ (n.factorization r) % 2 = 1 ∧ (n.factorization r) % 3 = 2)) :
    ∃ r' ∈ n.primeFactors \ {2, 3},
      r' % 3 = 2 ∧ (n.factorization r') % 2 = 1 ∧ 3 ∣ n.factorization r' := by
  obtain ⟨hrPF, -⟩ := Finset.mem_sdiff.mp hr
  have hrprime : r.Prime := (Nat.mem_primeFactors.mp hrPF).1
  have he0 : 0 < n.factorization r := factorization_pos_of_mem hA.1.ne' hrPF
  have hDr : 1 ≤ (padicValNat 3 (S r (n.factorization r)) : ℤ)
      - (padicValNat 3 (U r (n.factorization r)) : ℤ) := by
    rcases hpos with ⟨hm, hdvd⟩ | ⟨hm, he, hm3⟩
    · rw [v3_diff_of_mod_one hrprime hm]
      have hv : 1 ≤ padicValNat 3 (n.factorization r + 1) := by
        haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        exact one_le_padicValNat_of_dvd (by omega) hdvd
      exact_mod_cast hv
    · rw [v3_diff_of_mod_two_odd hrprime hm he]
      have hv1 : padicValNat 3 (n.factorization r) = 0 := by
        apply padicValNat.eq_zero_of_not_dvd
        omega
      have hv2 : 1 ≤ padicValNat 3 ((n.factorization r + 1) / 2) := by
        haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        exact one_le_padicValNat_of_dvd (by omega) (by omega)
      have hv2' : (1 : ℤ) ≤ (padicValNat 3 ((n.factorization r + 1) / 2) : ℤ) := by
        exact_mod_cast hv2
      rw [hv1]
      simp only [Nat.cast_zero]
      omega
  by_contra hcon
  have hge : ∀ r' ∈ n.primeFactors \ {2, 3},
      0 ≤ (padicValNat 3 (S r' (n.factorization r')) : ℤ)
        - (padicValNat 3 (U r' (n.factorization r')) : ℤ) := by
    intro r' hr'
    by_contra hlt
    have hneg : (padicValNat 3 (S r' (n.factorization r')) : ℤ)
        - (padicValNat 3 (U r' (n.factorization r')) : ℤ) < 0 :=
      lt_of_not_ge hlt
    exact hcon ⟨r', hr', v3_diff_neg_imp hr' hneg⟩
  have hsumge : 0 ≤ ∑ r' ∈ (n.primeFactors \ {2, 3}).erase r,
      ((padicValNat 3 (S r' (n.factorization r')) : ℤ)
        - (padicValNat 3 (U r' (n.factorization r')) : ℤ)) :=
    Finset.sum_nonneg (fun r' hr' => hge r' (Finset.mem_of_mem_erase hr'))
  have hsplit := Finset.add_sum_erase (n.primeFactors \ {2, 3})
    (fun r' => (padicValNat 3 (S r' (n.factorization r')) : ℤ)
      - (padicValNat 3 (U r' (n.factorization r')) : ℤ)) hr
  have hbal := eq3_balance hA ha h3 hb
  omega

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
