/-
Part 20: the endpoint. If `v₂(n) = 2` and `v₃(n) = 3` then
`n % 216 = 108` (purely from the two factorization values), and under
the equation `A n` every other prime then has exponent exactly `1`
(the rest product is `1` and each factor is `≥ 1`). So the whole
theorem is reduced to forcing `v₂(n) = 2 ∧ v₃(n) = 3`. Imports the
frozen, verified `Sol63880Part19`.
-/
import Sol63880Part19

open OeisA63880

namespace Muse

/-- The endpoint arithmetic: `v₂(n) = 2` and `v₃(n) = 3` give
`n % 216 = 108`. -/
theorem mod_216_of_a_two_b_three {n : ℕ} (hn : n ≠ 0)
    (ha : n.factorization 2 = 2) (hb : n.factorization 3 = 3) :
    n % 216 = 108 := by
  have h4 : (2 : ℕ) ^ 2 ∣ n := by
    have h := Nat.ordProj_dvd n 2
    rw [ha] at h
    exact h
  have h27 : (3 : ℕ) ^ 3 ∣ n := by
    have h := Nat.ordProj_dvd n 3
    rw [hb] at h
    exact h
  have h108 : (108 : ℕ) ∣ n := by
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h4 h27
    have hnum : (2 : ℕ) ^ 2 * 3 ^ 3 = 108 := by norm_num
    rw [hnum] at h
    exact h
  obtain ⟨m, hm⟩ := h108
  have hmodd : m % 2 = 1 := by
    by_contra hcon
    have h2m : 2 ∣ m := by
      have h0 : m % 2 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero h0
    obtain ⟨t, ht⟩ := h2m
    have h8 : (2 : ℕ) ^ 3 ∣ n := by
      refine ⟨27 * t, ?_⟩
      rw [hm, ht]
      ring
    have hle : 3 ≤ n.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp h8
    omega
  obtain ⟨k, hk⟩ : Odd m := Nat.odd_iff.mpr hmodd
  have hn_eq : n = 108 + k * 216 := by
    rw [hm, hk]
    ring
  rw [hn_eq, Nat.add_mul_mod_self_right]

/-- In the goal case `v₂(n) = 2`, `v₃(n) = 3`, every other prime
factor has exponent exactly `1`. -/
theorem factorization_eq_one_of_a_two_b_three {n : ℕ} (hA : A n)
    (ha : n.factorization 2 = 2) (hb : n.factorization 3 = 3) {q : ℕ}
    (hq : q ∈ n.primeFactors \ {2, 3}) : n.factorization q = 1 := by
  have hn : n ≠ 0 := hA.1.ne'
  obtain ⟨hqPF, -⟩ := Finset.mem_sdiff.mp hq
  have hqprime : q.Prime := (Nat.mem_primeFactors.mp hqPF).1
  have h27 : (3 : ℕ) ^ 3 ∣ n := by
    have h := Nat.ordProj_dvd n 3
    rw [hb] at h
    exact h
  have h3PF : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr
      ⟨Nat.prime_three, dvd_trans (dvd_pow_self 3 (by norm_num)) h27, hn⟩
  have hsplit := Finset.prod_eq_mul_prod_sdiff_singleton_of_mem
    (Finset.mem_sdiff.mpr ⟨h3PF, by simp⟩ :
      3 ∈ n.primeFactors \ {2})
    (fun x => R x (n.factorization x))
  have hset : (n.primeFactors \ {2}) \ {3} = n.primeFactors \ {2, 3} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
    tauto
  rw [hb, R_three_three, hset] at hsplit
  have hodd := odd_prod_eq_of_a_eq_two hA ha
  rw [hsplit] at hodd
  have hrest1 : ∏ x ∈ n.primeFactors \ {2, 3}, R x (n.factorization x) = 1 := by
    apply mul_left_cancel₀ (a := (10 : ℚ) / 7) (by norm_num)
    rw [mul_one]
    exact hodd
  have hsplitq := Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hq
    (fun x => R x (n.factorization x))
  have hco : 1 ≤ ∏ x ∈ (n.primeFactors \ {2, 3}) \ {q},
      R x (n.factorization x) :=
    one_le_prod_R hn (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1)
  have hRge : 1 ≤ R q (n.factorization q) :=
    R_ge_one (factorization_pos_of_mem hn hqPF)
  have hR1 : R q (n.factorization q) = 1 := by
    have hle : R q (n.factorization q) * 1 ≤ R q (n.factorization q) *
        ∏ x ∈ (n.primeFactors \ {2, 3}) \ {q}, R x (n.factorization x) :=
      mul_le_mul_of_nonneg_left hco (le_trans (by norm_num) hRge)
    rw [← hsplitq, hrest1] at hle
    exact le_antisymm (by linarith) hRge
  exact (R_eq_one_iff hqprime (factorization_pos_of_mem hn hqPF)).mp hR1

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
