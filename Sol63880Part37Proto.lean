/-
Sol63880Part37Proto.lean — BOUNDARY-01 prototype: the hardest case-(c)
middle-branch lemma, (p, e, q) = (11, 2, 127).

For 7147 < r ≤ 12909 the δ-averaging split runs: argmax r is killed by
the ψ-inequality (LB(r) > 4/r²), argmax 127 caps f ≤ 3, and each
f ∈ {2, 3} closes by the gcd leaf (G = 1 in both cases).

Solver of record: Muse.
-/

import Sol63880Part37S

namespace Muse

theorem mid_ne_11_2_127 {f g r : ℕ} (hf : 2 ≤ f) (hg : 2 ≤ g) (hr : r.Prime)
    (hqr : 127 < r) (hrB : r ≤ 12909) (hrB2 : 7147 < r) :
    R 127 f * R r g ≠ 12200 / 12103 := by
  intro h
  have hr2 : 2 ≤ r := hr.two_le
  have hrpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
  have hC : ∏ p ∈ ({127, r} : Finset ℕ), ((p : ℚ) / ((p : ℚ) - 1))
      = (127 : ℚ) / 126 * ((r : ℚ) / ((r : ℚ) - 1)) := by
    norm_num [Finset.prod_insert, Finset.prod_singleton]
  -- The deficit budget: LB(r) = (219600 - 17r) / (r * 219583).
  have hLB : (1 : ℚ) - (12200 / 12103 : ℚ)
        / (((127 : ℚ) / 126) * ((r : ℚ) / ((r : ℚ) - 1)))
      = (219600 - 17 * (r : ℚ)) / ((r : ℚ) * 219583) := by
    field_simp
    ring
  -- ψ(r) > 1 on the middle branch: N(r) ≥ N(12909) = 1019291, since
  -- N(r) - N(12909) = (12909 - r)(17r - 147) ≥ 0 there.
  have hN : (1019291 : ℚ)
      ≤ (r : ℚ) * (219600 - 17 * (r : ℚ)) - 878332 := by
    have hfac : (r : ℚ) * (219600 - 17 * (r : ℚ)) - 878332 - 1019291
        = ((12909 : ℚ) - r) * (17 * (r : ℚ) - 147) := by ring
    have h1 : (0 : ℚ) ≤ (12909 : ℚ) - (r : ℚ) := by
      have hle : (r : ℚ) ≤ 12909 := by exact_mod_cast hrB
      linarith
    have h2 : (0 : ℚ) ≤ 17 * (r : ℚ) - 147 := by
      have hgt : (7147 : ℚ) < (r : ℚ) := by exact_mod_cast hrB2
      linarith
    nlinarith [mul_nonneg h1 h2]
  -- Hence LB(r) > 4/r².
  have hLBgt : (4 : ℚ) / (r : ℚ) ^ 2
      < 1 - (12200 / 12103 : ℚ)
        / (((127 : ℚ) / 126) * ((r : ℚ) / ((r : ℚ) - 1))) := by
    rw [hLB, div_lt_iff₀ (by positivity : (0 : ℚ) < (r : ℚ) ^ 2),
      div_mul_eq_mul_div,
      lt_div_iff₀ (by positivity : (0 : ℚ) < (r : ℚ) * 219583)]
    have h4 : (1897623 : ℚ) ≤ (r : ℚ) * (219600 - 17 * (r : ℚ)) := by
      linarith [hN]
    nlinarith [h4, hrpos, mul_pos hrpos hrpos]
  -- So τ_e is below the ceiling product.
  have htau : (12200 / 12103 : ℚ)
      < (127 : ℚ) / 126 * ((r : ℚ) / ((r : ℚ) - 1)) := by
    have hCp : (0 : ℚ) < (127 : ℚ) / 126 * ((r : ℚ) / ((r : ℚ) - 1)) := by
      positivity
    have h1 : (12200 / 12103 : ℚ)
        / (((127 : ℚ) / 126) * ((r : ℚ) / ((r : ℚ) - 1))) < 1 := by
      have h0 : (0 : ℚ) < 1 - (12200 / 12103 : ℚ)
          / (((127 : ℚ) / 126) * ((r : ℚ) / ((r : ℚ) - 1))) := by
        have hpos : (0 : ℚ) < (4 : ℚ) / (r : ℚ) ^ 2 := by positivity
        linarith [hLBgt, hpos]
      linarith
    rwa [div_lt_one hCp] at h1
  -- δ-averaging over {127, r}.
  have hprod : ∏ p ∈ ({127, r} : Finset ℕ),
      R p ((fun p => if p = 127 then f else g) p) = R 127 f * R r g := by
    simp [Finset.prod_insert, Finset.prod_singleton, mul_assoc]
  have hτ : ∏ p ∈ ({127, r} : Finset ℕ),
      R p ((fun p => if p = 127 then f else g) p) = 12200 / 12103 := by
    rw [hprod]; exact h
  have hp11 : ∀ p ∈ ({127, r} : Finset ℕ), 11 ≤ p := by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl <;> omega
  obtain ⟨s, hs_mem, hsδ⟩ := exists_delta_ge_of_prod_eq
    (t := ({127, r} : Finset ℕ)) (ht := by decide) hp11
    (e := fun p => if p = 127 then f else g) (τ := 12200 / 12103) hτ htau
  have hcard : ({127, r} : Finset ℕ).card = 2 := by
    rw [Finset.card_pair (by omega : (127 : ℕ) ≠ r)]
  rw [hcard, hC] at hsδ
  have he127 : (fun p => if p = 127 then f else g) 127 = f := if_pos rfl
  have her : (fun p => if p = 127 then f else g) r = g :=
    if_neg (by omega : r ≠ 127)
  have hs : s = 127 ∨ s = r := by simpa using hs_mem
  rcases hs with hseq | hseq
  · -- argmax 127: θ₃/2 ≤ LB/2 caps f ≤ 3.
    rw [hseq] at hsδ
    have hsδ' : (1 - (12200 / 12103 : ℚ)
          / (((127 : ℚ) / 126) * ((r : ℚ) / ((r : ℚ) - 1)))) / 2
        ≤ delta 127 f := by
      simpa [he127] using hsδ
    have hth : (7 / 134980807 : ℚ) / 2
        ≤ (1 - (12200 / 12103 : ℚ)
          / (((127 : ℚ) / 126) * ((r : ℚ) / ((r : ℚ) - 1)))) / 2 := by
      have hdiff : (1 - (12200 / 12103 : ℚ)
            / (((127 : ℚ) / 126) * ((r : ℚ) / ((r : ℚ) - 1))))
            - 7 / 134980807
          = (219600 * ((12909 : ℚ) - r)) / (12909 * (r : ℚ) * 219583) := by
        rw [hLB]
        field_simp
        ring
      have hnn : (0 : ℚ) ≤
          (219600 * ((12909 : ℚ) - r)) / (12909 * (r : ℚ) * 219583) := by
        apply div_nonneg _ (by positivity)
        have hle : (r : ℚ) ≤ 12909 := by exact_mod_cast hrB
        nlinarith [hle]
      linarith [hdiff, hnn]
    have hcap : f ≤ 3 := exp_le_of_delta_ge (by norm_num : 2 ≤ 127)
      (le_trans hth hsδ')
      (by norm_num [delta, U] : delta 127 (3 + 1) < (7 / 134980807 : ℚ) / 2)
    interval_cases f
    · -- f = 2: residual 196786000/196758471, G = 1.
      have hR2 : R 127 2 = 16257 / 16130 := by
        norm_num [R, S, U, Finset.sum_range_succ]
      have hRg : R r g = 196786000 / 196758471 := by
        rw [hR2] at h
        field_simp at h ⊢
        linarith [h]
      have hnat : 196758471 * S r g = 196786000 * U r g := by
        have hq : (S r g : ℚ) / (U r g : ℚ)
            = (196786000 : ℚ) / 196758471 := hRg
        have hU : (0 : ℚ) < (U r g : ℚ) := by
          have hpos : 0 < U r g := by
            rw [show U r g = 1 + r ^ g from rfl]
            omega
          exact_mod_cast hpos
        have hB : (0 : ℚ) < (196758471 : ℚ) := by norm_num
        rw [div_eq_div_iff hU hB, mul_comm] at hq
        exact_mod_cast hq
      obtain ⟨hd1, hd2⟩ := dvd_sub_one_of_R_eq hr hg
        (by norm_num : 1 ≤ 196786000) (by norm_num : 1 ≤ 196758471)
        (by decide : Nat.Coprime 196786000 196758471) hnat
      have hG : r ∣ Nat.gcd (196786000 - 1) (196758471 - 1) :=
        Nat.dvd_gcd hd1 hd2
      rw [show Nat.gcd (196786000 - 1) (196758471 - 1) = 1 by decide] at hG
      have hle := Nat.le_of_dvd (by norm_num : 0 < 1) hG
      omega
    · -- f = 3: residual 1501820/1501703, G = 1.
      have hR3 : R 127 3 = 16130 / 16003 := by
        norm_num [R, S, U, Finset.sum_range_succ]
      have hRg : R r g = 1501820 / 1501703 := by
        rw [hR3] at h
        field_simp at h ⊢
        linarith [h]
      have hnat : 1501703 * S r g = 1501820 * U r g := by
        have hq : (S r g : ℚ) / (U r g : ℚ)
            = (1501820 : ℚ) / 1501703 := hRg
        have hU : (0 : ℚ) < (U r g : ℚ) := by
          have hpos : 0 < U r g := by
            rw [show U r g = 1 + r ^ g from rfl]
            omega
          exact_mod_cast hpos
        have hB : (0 : ℚ) < (1501703 : ℚ) := by norm_num
        rw [div_eq_div_iff hU hB, mul_comm] at hq
        exact_mod_cast hq
      obtain ⟨hd1, hd2⟩ := dvd_sub_one_of_R_eq hr hg
        (by norm_num : 1 ≤ 1501820) (by norm_num : 1 ≤ 1501703)
        (by decide : Nat.Coprime 1501820 1501703) hnat
      have hG : r ∣ Nat.gcd (1501820 - 1) (1501703 - 1) :=
        Nat.dvd_gcd hd1 hd2
      rw [show Nat.gcd (1501820 - 1) (1501703 - 1) = 1 by decide] at hG
      have hle := Nat.le_of_dvd (by norm_num : 0 < 1) hG
      omega

  · -- argmax r: δ(r, g) ≥ LB/2, but δ(r, g) ≤ 2/r² < LB/2.
    rw [hseq] at hsδ
    have hsδ' : (1 - (12200 / 12103 : ℚ)
          / (((127 : ℚ) / 126) * ((r : ℚ) / ((r : ℚ) - 1)))) / 2
        ≤ delta r g := by
      simpa [her] using hsδ
    have hδ2 : delta r g ≤ 2 / (r : ℚ) ^ 2 := delta_le_two_div_sq hr2 hg
    have hLB2 : (2 : ℚ) / (r : ℚ) ^ 2
        < (1 - (12200 / 12103 : ℚ)
          / (((127 : ℚ) / 126) * ((r : ℚ) / ((r : ℚ) - 1)))) / 2 := by
      linarith [hLBgt]
    linarith [hsδ', hδ2, hLB2]
end Muse

-- cold-run verification bust (BOUNDARY-01 final acceptance)
