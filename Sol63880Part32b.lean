/-
Sol63880Part32b.lean — round-3 tools, second half: the reduced
equation and reduced divisibility (general in A, B and the index set),
and positive-net extraction for the Eq7 / Eq13 ledgers.

Split from Sol63880Part32.lean (2026-12-04): the single file kept being
killed by VM restarts before its ~15–35 min compile finished, so it is
now compiled in two halves, each frozen separately.

Solver of record: Muse.
-/

import Sol63880Part32a

open OeisA63880
open scoped ArithmeticFunction.sigma

namespace Muse

/-- The reduced equation: cancelling the per-prime gcd product from
`B * ∏ S = A * ∏ U` leaves `B * ∏ sred = A * ∏ ured`. -/
theorem reduced_eq {t : Finset ℕ} {e : ℕ → ℕ} {A B : ℕ}
    (heq : B * ∏ p ∈ t, S p (e p) = A * ∏ p ∈ t, U p (e p)) :
    B * ∏ p ∈ t, sred p (e p) = A * ∏ p ∈ t, ured p (e p) := by
  have hS : ∀ p ∈ t, S p (e p)
      = Nat.gcd (S p (e p)) (U p (e p)) * sred p (e p) :=
    fun p _ => (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hU : ∀ p ∈ t, U p (e p)
      = Nat.gcd (S p (e p)) (U p (e p)) * ured p (e p) :=
    fun p _ => (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  rw [Finset.prod_congr rfl hS, Finset.prod_congr rfl hU,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib] at heq
  have hgpos : 0 < ∏ p ∈ t, Nat.gcd (S p (e p)) (U p (e p)) :=
    Finset.prod_pos (fun p _ => Nat.gcd_pos_of_pos_left _ (S_pos p (e p)))
  have heq2 : (∏ p ∈ t, Nat.gcd (S p (e p)) (U p (e p)))
        * (B * ∏ p ∈ t, sred p (e p))
      = (∏ p ∈ t, Nat.gcd (S p (e p)) (U p (e p)))
        * (A * ∏ p ∈ t, ured p (e p)) := by
    have h1 : (∏ p ∈ t, Nat.gcd (S p (e p)) (U p (e p)))
          * (B * ∏ p ∈ t, sred p (e p))
        = B * ((∏ p ∈ t, Nat.gcd (S p (e p)) (U p (e p)))
          * ∏ p ∈ t, sred p (e p)) := by ring
    have h2 : (∏ p ∈ t, Nat.gcd (S p (e p)) (U p (e p)))
          * (A * ∏ p ∈ t, ured p (e p))
        = A * ((∏ p ∈ t, Nat.gcd (S p (e p)) (U p (e p)))
          * ∏ p ∈ t, ured p (e p)) := by ring
    rw [h1, h2, heq]
  exact Nat.mul_left_cancel hgpos heq2

/-- Reduced divisibility, `U` side: `ured P` divides `B` times the
product of the other reduced numerators. -/
theorem ured_dvd {t : Finset ℕ} {e : ℕ → ℕ} {A B : ℕ}
    (heq : B * ∏ p ∈ t, S p (e p) = A * ∏ p ∈ t, U p (e p))
    {P : ℕ} (hP : P ∈ t) :
    ured P (e P) ∣ B * ∏ q ∈ t \ {P}, sred q (e q) := by
  have hred := reduced_eq heq
  have hsplit_s := Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hP
    (fun p => sred p (e p))
  have hsplit_u := Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hP
    (fun p => ured p (e p))
  rw [hsplit_s, hsplit_u] at hred
  have hcop : Nat.Coprime (ured P (e P)) (sred P (e P)) :=
    (coprime_sred_ured P (e P)).symm
  have hdvd : ured P (e P)
      ∣ (B * ∏ q ∈ t \ {P}, sred q (e q)) * sred P (e P) := by
    use A * ∏ q ∈ t \ {P}, ured q (e q)
    calc (B * ∏ q ∈ t \ {P}, sred q (e q)) * sred P (e P)
        = B * (sred P (e P) * ∏ q ∈ t \ {P}, sred q (e q)) := by ring
      _ = A * (ured P (e P) * ∏ q ∈ t \ {P}, ured q (e q)) := hred
      _ = ured P (e P) * (A * ∏ q ∈ t \ {P}, ured q (e q)) := by ring
  exact hcop.dvd_of_dvd_mul_right hdvd

/-- Reduced divisibility, `S` side: `sred P` divides `A` times the
product of the other reduced denominators. -/
theorem sred_dvd {t : Finset ℕ} {e : ℕ → ℕ} {A B : ℕ}
    (heq : B * ∏ p ∈ t, S p (e p) = A * ∏ p ∈ t, U p (e p))
    {P : ℕ} (hP : P ∈ t) :
    sred P (e P) ∣ A * ∏ q ∈ t \ {P}, ured q (e q) := by
  have hred := reduced_eq heq
  have hsplit_s := Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hP
    (fun p => sred p (e p))
  have hsplit_u := Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hP
    (fun p => ured p (e p))
  rw [hsplit_s, hsplit_u] at hred
  have hcop : Nat.Coprime (sred P (e P)) (ured P (e P)) :=
    coprime_sred_ured P (e P)
  have hdvd : sred P (e P)
      ∣ (A * ∏ q ∈ t \ {P}, ured q (e q)) * ured P (e P) := by
    use B * ∏ q ∈ t \ {P}, sred q (e q)
    calc (A * ∏ q ∈ t \ {P}, ured q (e q)) * ured P (e P)
        = A * (ured P (e P) * ∏ q ∈ t \ {P}, ured q (e q)) := by ring
      _ = B * (sred P (e P) * ∏ q ∈ t \ {P}, sred q (e q)) := hred.symm
      _ = sred P (e P) * (B * ∏ q ∈ t \ {P}, sred q (e q)) := by ring
  exact hcop.dvd_of_dvd_mul_right hdvd

/-- Size form of the `U`-side reduced divisibility. -/
theorem ured_le {t : Finset ℕ} {e : ℕ → ℕ} {A B : ℕ}
    (heq : B * ∏ p ∈ t, S p (e p) = A * ∏ p ∈ t, U p (e p))
    (hB : 0 < B) {P : ℕ} (hP : P ∈ t) :
    ured P (e P) ≤ B * ∏ q ∈ t \ {P}, sred q (e q) :=
  Nat.le_of_dvd
    (mul_pos hB (Finset.prod_pos (fun q _ => sred_pos q (e q))))
    (ured_dvd heq hP)

/-- In the `a = 2`, `b = 2` case, some rest prime carries a positive
net `7`-adic balance; in particular its exponent is at least `2`
(an exponent-`1` prime has `S = U` and net zero). -/
theorem exists_seven_pos_net {n : ℕ} (hA : A n) (ha : n.factorization 2 = 2)
    (h3 : 3 ∈ n.primeFactors) (hb : n.factorization 3 = 2) :
    ∃ p ∈ n.primeFactors \ {2, 3},
      padicValNat 7 (S p (n.factorization p))
        < padicValNat 7 (U p (n.factorization p)) ∧
      2 ≤ n.factorization p := by
  have h := eq7_rest hA ha h3 hb
  have hlt : ∑ p ∈ n.primeFactors \ {2, 3}, padicValNat 7 (S p (n.factorization p))
      < ∑ p ∈ n.primeFactors \ {2, 3}, padicValNat 7 (U p (n.factorization p)) := by
    omega
  obtain ⟨p, hp, hltp⟩ := Finset.exists_lt_of_sum_lt hlt
  refine ⟨p, hp, hltp, ?_⟩
  have hge : 1 ≤ n.factorization p :=
    factorization_pos_of_mem hA.1.ne' (Finset.mem_sdiff.mp hp).1
  by_contra hcon
  push Not at hcon
  have he1 : n.factorization p = 1 := by omega
  have hSU : S p 1 = U p 1 := by
    simp [S, U, Finset.sum_range_succ]
  rw [he1, hSU] at hltp
  exact lt_irrefl _ hltp

/-- The `13` analogue of `exists_seven_pos_net`. -/
theorem exists_thirteen_pos_net {n : ℕ} (hA : A n) (ha : n.factorization 2 = 2)
    (h3 : 3 ∈ n.primeFactors) (hb : n.factorization 3 = 2) :
    ∃ p ∈ n.primeFactors \ {2, 3},
      padicValNat 13 (S p (n.factorization p))
        < padicValNat 13 (U p (n.factorization p)) ∧
      2 ≤ n.factorization p := by
  have h := eq13_rest hA ha h3 hb
  have hlt : ∑ p ∈ n.primeFactors \ {2, 3}, padicValNat 13 (S p (n.factorization p))
      < ∑ p ∈ n.primeFactors \ {2, 3}, padicValNat 13 (U p (n.factorization p)) := by
    omega
  obtain ⟨p, hp, hltp⟩ := Finset.exists_lt_of_sum_lt hlt
  refine ⟨p, hp, hltp, ?_⟩
  have hge : 1 ≤ n.factorization p :=
    factorization_pos_of_mem hA.1.ne' (Finset.mem_sdiff.mp hp).1
  by_contra hcon
  push Not at hcon
  have he1 : n.factorization p = 1 := by omega
  have hSU : S p 1 = U p 1 := by
    simp [S, U, Finset.sum_range_succ]
  rw [he1, hSU] at hltp
  exact lt_irrefl _ hltp

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
