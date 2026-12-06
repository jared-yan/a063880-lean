/-
Part 28: the Mersenne hook for H2. From Part 27's odd-part
equation `(2 ^ (a + 1) - 1) * σ(m) = 2 * (2 ^ a + 1) * usigma(m)`:
every prime `ℓ ∣ 2 ^ (a + 1) - 1` with `ℓ ≠ 3` is coprime to
`2 * (2 ^ a + 1)` (any common divisor of `2 ^ (a + 1) - 1` and
`2 ^ a + 1` divides `3`), hence divides `usigma(m)`, hence
divides some local factor `U q (e_q)` at an odd prime `q` — and
Part 24's hook criterion then bounds `v₂(e_q) < v₂(ℓ - 1)`.
Imports the frozen, verified `Sol63880Part27`.
-/
import Sol63880Part27

open OeisA63880
open scoped ArithmeticFunction.sigma

namespace Muse

/-- A prime divisor of `2 ^ (a + 1) - 1` is never `2`. -/
theorem mersenne_prime_ne_two {a ℓ : ℕ} (hℓ : ℓ.Prime)
    (hC : ℓ ∣ 2 ^ (a + 1) - 1) : ℓ ≠ 2 := by
  intro hcon
  rw [hcon] at hC
  have hpow : (2 : ℕ) ∣ 2 ^ (a + 1) := dvd_pow_self 2 (by omega)
  have h := Nat.dvd_sub hpow hC
  have h1 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by norm_num)
  have he : 2 ^ (a + 1) - (2 ^ (a + 1) - 1) = 1 := by omega
  rw [he] at h
  exact absurd h (by norm_num)

/-- A prime divisor of `2 ^ (a + 1) - 1` other than `3` does
not divide `2 ^ a + 1`: a common divisor would divide
`(2 ^ (a + 1) + 2) - (2 ^ (a + 1) - 1) = 3`. -/
theorem mersenne_not_dvd_succ {a ℓ : ℕ} (hℓ : ℓ.Prime)
    (hC : ℓ ∣ 2 ^ (a + 1) - 1) (h3 : ℓ ≠ 3) : ¬ ℓ ∣ 2 ^ a + 1 := by
  intro hD
  have h1 : ℓ ∣ 2 ^ (a + 1) + 2 := by
    have h := dvd_mul_of_dvd_right hD 2
    have h2 : 2 * (2 ^ a + 1) = 2 ^ (a + 1) + 2 := by
      rw [pow_succ']; ring
    rwa [h2] at h
  have h3dvd : ℓ ∣ 3 := by
    have h := Nat.dvd_sub h1 hC
    have hpow : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by norm_num)
    have he : (2 ^ (a + 1) + 2) - (2 ^ (a + 1) - 1) = 3 := by omega
    rwa [he] at h
  rcases (Nat.dvd_prime Nat.prime_three).mp h3dvd with h | h
  · exact hℓ.ne_one h
  · exact h3 h

/-- The Mersenne hook: every prime `ℓ ∣ 2 ^ (a + 1) - 1` with
`ℓ ≠ 3` divides some `U q (n.factorization q)` at an odd
prime `q`. -/
theorem exists_mersenne_hook {n : ℕ} (hA : A n) (h2 : 2 ∈ n.primeFactors)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓC : ℓ ∣ 2 ^ (n.factorization 2 + 1) - 1)
    (hℓ3 : ℓ ≠ 3) :
    ∃ q ∈ n.primeFactors \ {2}, ℓ ∣ U q (n.factorization q) := by
  have hcop : Nat.Coprime ℓ (2 * (2 ^ n.factorization 2 + 1)) := by
    rw [hℓ.coprime_iff_not_dvd]
    intro hdvd
    rcases (Nat.Prime.dvd_mul hℓ).mp hdvd with h | h
    · rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h1
      · exact hℓ.ne_one h1
      · exact mersenne_prime_ne_two hℓ hℓC h1
    · exact mersenne_not_dvd_succ hℓ hℓC hℓ3 h
  have hEq := odd_part_eq hA h2
  have hdvd : ℓ ∣ 2 * (2 ^ n.factorization 2 + 1)
      * usigma (∏ p ∈ n.primeFactors \ {2}, p ^ n.factorization p) := by
    have h : ℓ ∣ (2 ^ (n.factorization 2 + 1) - 1)
        * σ 1 (∏ p ∈ n.primeFactors \ {2}, p ^ n.factorization p) :=
      dvd_mul_of_dvd_left hℓC _
    rwa [hEq] at h
  have hu : ℓ ∣ usigma (∏ p ∈ n.primeFactors \ {2}, p ^ n.factorization p) :=
    hcop.dvd_of_dvd_mul_left hdvd
  rw [usigma_odd_part hA.1] at hu
  exact (Prime.dvd_finsetProd_iff hℓ.prime _).mp hu

/-- The Mersenne hook with its 2-adic consequence: the hooked
prime `q` satisfies `v₂(e_q) < v₂(ℓ - 1)`. -/
theorem exists_mersenne_hook_v2 {n : ℕ} (hA : A n) (h2 : 2 ∈ n.primeFactors)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓC : ℓ ∣ 2 ^ (n.factorization 2 + 1) - 1)
    (hℓ3 : ℓ ≠ 3) :
    ∃ q ∈ n.primeFactors \ {2},
      ℓ ∣ U q (n.factorization q)
        ∧ padicValNat 2 (n.factorization q) < padicValNat 2 (ℓ - 1) := by
  obtain ⟨q, hq, hqdvd⟩ := exists_mersenne_hook hA h2 hℓ hℓC hℓ3
  exact ⟨q, hq, hqdvd,
    hook_criterion hℓ (mersenne_prime_ne_two hℓ hℓC) hqdvd⟩

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
