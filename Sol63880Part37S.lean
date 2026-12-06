/-
Sol63880Part37S.lean — BOUNDARY-01 skipped pairs: shared infrastructure.
The gcd leaf (a prime matching a reduced residual `A / B` divides both
`A - 1` and `B - 1`) and antitonicity of `R(·, 2)` in the prime.

Solver of record: Muse.
-/

import Sol63880Part36

namespace Muse

/-- The gcd leaf: if `R r g = A / B` in lowest terms, in the
cross-multiplied form `B * S r g = A * U r g`, then `r ∣ A - 1` and
`r ∣ B - 1`. From Part 32, `S = d * A` and `U = d * B` with
`d = gcd(S, U) ∈ {1, r + 1}`; since `S ≡ U ≡ 1 (mod r)` and
`d ≡ 1 (mod r)`, both `A ≡ 1` and `B ≡ 1 (mod r)`. -/
theorem dvd_sub_one_of_R_eq {r g A B : ℕ} (hr : r.Prime) (hg : 1 ≤ g)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hcop : Nat.Coprime A B)
    (h : B * S r g = A * U r g) : r ∣ A - 1 ∧ r ∣ B - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  have hred : B * sred r (k + 1) = A * ured r (k + 1) := by
    have h2 := reduced_eq (t := {r}) (e := fun _ => k + 1) (A := A) (B := B)
      (by simpa using h)
    simpa using h2
  have hsred_dvd : sred r (k + 1) ∣ A := by
    have h2 := sred_dvd (t := {r}) (e := fun _ => k + 1) (A := A) (B := B)
      (by simpa using h) (P := r) (by simp)
    simpa using h2
  have hured_dvd : ured r (k + 1) ∣ B := by
    have h2 := ured_dvd (t := {r}) (e := fun _ => k + 1) (A := A) (B := B)
      (by simpa using h) (P := r) (by simp)
    simpa using h2
  have hsred : sred r (k + 1) = A := by
    apply Nat.dvd_antisymm hsred_dvd
    have h1 : A ∣ B * sred r (k + 1) := ⟨ured r (k + 1), hred⟩
    exact hcop.dvd_of_dvd_mul_left h1
  have hured : ured r (k + 1) = B := by
    apply Nat.dvd_antisymm hured_dvd
    have h1 : B ∣ A * ured r (k + 1) := ⟨sred r (k + 1), hred.symm⟩
    exact hcop.symm.dvd_of_dvd_mul_left h1
  have hS : S r (k + 1) = Nat.gcd (S r (k + 1)) (U r (k + 1)) * A := by
    conv_lhs => rw [show S r (k + 1)
      = Nat.gcd (S r (k + 1)) (U r (k + 1)) * sred r (k + 1) from
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm]
    rw [hsred]
  have hU : U r (k + 1) = Nat.gcd (S r (k + 1)) (U r (k + 1)) * B := by
    conv_lhs => rw [show U r (k + 1)
      = Nat.gcd (S r (k + 1)) (U r (k + 1)) * ured r (k + 1) from
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm]
    rw [hured]
  have hd : Nat.gcd (S r (k + 1)) (U r (k + 1)) = 1
      ∨ Nat.gcd (S r (k + 1)) (U r (k + 1)) = r + 1 := by
    rw [gcd_S_U hr]
    by_cases he : (k + 1) % 2 = 0 <;> simp [he]
  have hrS : r ∣ S r (k + 1) - 1 := by
    have h : S r (k + 1)
        = 1 + (∑ i ∈ Finset.range (k + 1), r ^ i) * r := by
      show (∑ i ∈ Finset.range (k + 1 + 1), r ^ i)
        = 1 + (∑ i ∈ Finset.range (k + 1), r ^ i) * r
      rw [Finset.sum_range_succ']
      simp only [pow_succ, pow_zero]
      rw [← Finset.sum_mul]
      ring
    rw [h, Nat.add_sub_cancel_left]
    exact ⟨_, by ring⟩
  have hrU : r ∣ U r (k + 1) - 1 := by
    have h : U r (k + 1) = 1 + r * r ^ k := by
      show 1 + r ^ (k + 1) = 1 + r * r ^ k
      rw [pow_succ']
    rw [h, Nat.add_sub_cancel_left]
    exact ⟨r ^ k, rfl⟩
  rcases hd with hd | hd
  · refine ⟨?_, ?_⟩
    · have h1 : S r (k + 1) - 1 = A - 1 := by rw [hS, hd, one_mul]
      rwa [h1] at hrS
    · have h1 : U r (k + 1) - 1 = B - 1 := by rw [hU, hd, one_mul]
      rwa [h1] at hrU
  · have hSA : S r (k + 1) - 1 = r * A + (A - 1) := by
      have e : (r + 1) * A = r * A + A := by ring
      rw [hS, hd, e]
      omega
    have hUB : U r (k + 1) - 1 = r * B + (B - 1) := by
      have e : (r + 1) * B = r * B + B := by ring
      rw [hU, hd, e]
      omega
    refine ⟨?_, ?_⟩
    · obtain ⟨c, hc⟩ := hSA ▸ hrS
      refine ⟨c - A, ?_⟩
      have h1 : A - 1 = r * c - r * A := by omega
      rw [h1, ← mul_tsub]
    · obtain ⟨c, hc⟩ := hUB ▸ hrU
      refine ⟨c - B, ?_⟩
      have h1 : B - 1 = r * c - r * B := by omega
      rw [h1, ← mul_tsub]

/-- `R(·, 2)` is antitone in the prime: for `2 ≤ a ≤ b`,
`R b 2 ≤ R a 2`, since `R x 2 = (1 + x + x²) / (1 + x²)` and the
difference of the two sides is `(b - a)(ab - 1) / ((1 + a²)(1 + b²))`. -/
theorem R_two_antitone {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    R b 2 ≤ R a 2 := by
  have hS : ∀ x : ℕ, (S x 2 : ℚ) = 1 + (x : ℚ) + (x : ℚ) ^ 2 := by
    intro x
    have h : S x 2 = 1 + x + x ^ 2 := by
      simp only [S, Finset.sum_range_succ, Finset.sum_range_zero,
        pow_zero, pow_one]
      ring
    rw [h]
    push_cast
    ring
  have hU : ∀ x : ℕ, (U x 2 : ℚ) = 1 + (x : ℚ) ^ 2 := by
    intro x
    show ((1 + x ^ 2 : ℕ) : ℚ) = 1 + (x : ℚ) ^ 2
    push_cast
    ring
  have hR : ∀ x : ℕ, R x 2
      = (1 + (x : ℚ) + (x : ℚ) ^ 2) / (1 + (x : ℚ) ^ 2) := by
    intro x
    show (S x 2 : ℚ) / (U x 2 : ℚ) = _
    rw [hS, hU]
  rw [hR b, hR a, div_le_iff₀ (by positivity : (0 : ℚ) < 1 + (b : ℚ) ^ 2),
    div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℚ) < 1 + (a : ℚ) ^ 2)]
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hb' : (2 : ℚ) ≤ b := le_trans ha' hab'
  have h1 : (0 : ℚ) ≤ ((b : ℚ) - a) * ((a : ℚ) * b - 1) := by
    apply mul_nonneg (by linarith)
    have h2 : (0 : ℚ) ≤ ((a : ℚ) - 2) * ((b : ℚ) - 2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have h2 : (1 + (a : ℚ) + (a : ℚ) ^ 2) * (1 + (b : ℚ) ^ 2)
      - ((1 + (b : ℚ) + (b : ℚ) ^ 2) * (1 + (a : ℚ) ^ 2))
      = ((b : ℚ) - a) * ((a : ℚ) * b - 1) := by ring
  linarith

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
