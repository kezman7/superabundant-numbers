module
public import SuperabundantBounds.AsymptoticTransfer
@[expose] public section
namespace SuperabundantBounds
open Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Compare a threshold with 1/b using only natural powers. -/
theorem cutoffTest {p k b : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    (1 < caThreshold p k * (b:ℝ) ↔ p * powerSum p k ^ b < (powerSum p k + 1)^b) ∧
    (caThreshold p k * (b:ℝ) < 1 ↔ (powerSum p k + 1)^b < p * powerSum p k ^ b) := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hs : (0:ℝ)<powerSum p k := Nat.cast_pos.mpr (powerSum_pos hp.pos hk)
  have he : (p:ℝ) ^ (caThreshold p k * (b:ℝ)) =
      ((powerSum p k:ℝ)+1)^b / (powerSum p k:ℝ)^b := by
    rw [Real.rpow_mul_natCast (by positivity), caThreshold_rpow hp hk, ←div_pow,
      add_div, div_self hs.ne']
  constructor
  · rw [←Real.rpow_lt_rpow_left_iff hp1, he, Real.rpow_one, lt_div_iff₀ (pow_pos hs b)]
    exact_mod_cast Iff.rfl
  · rw [←Real.rpow_lt_rpow_left_iff hp1, he, Real.rpow_one, div_lt_iff₀ (pow_pos hs b)]
    exact_mod_cast Iff.rfl

theorem localBest (x : PPInput) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    caLocal x.e p j ≤ caLocal x.e p ((leastL x).factorization p) := by
  let n := leastL x
  let u := n/p^n.factorization p
  have h := (leastL_spec x).1.1
  have hn : 0<n := h.1
  have hu : 0<u := Nat.ordCompl_pos p hn.ne'
  have hc : p.Coprime u := Nat.coprime_ordCompl hp hn.ne'
  have H : ∀ i, caValue x.e (p^i*u) = caLocal x.e p i * caValue x.e u := by
    intro i
    rw [caValue_mul_of_coprime (hc.pow_left _),caValue_prime_pow hp]
  apply le_of_mul_le_mul_right _ (caValue_pos hu x.e)
  rw [←H,←H,show p^n.factorization p*u=n from Nat.ordProj_mul_ordCompl_eq_self n p]
  exact h.2 _ (Nat.mul_pos (pow_pos hp.pos _) hu)

theorem localBounds (x : PPInput) {p : ℕ} (hp : p.Prime) :
    caThreshold p ((leastL x).factorization p + 1) ≤ x.e ∧
    (0 < (leastL x).factorization p → x.e ≤ caThreshold p ((leastL x).factorization p)) := by
  generalize hk : (leastL x).factorization p = k
  have H := localBest x hp
  rw [hk] at H
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hh := Real.rpow_pos_of_pos (zero_lt_one.trans hp1) x.e
  constructor
  · apply (Real.rpow_le_rpow_left_iff hp1).mp
    rw [caThreshold_rpow hp (Nat.succ_pos _)]
    apply le_of_mul_le_mul_left _ (caLocal_pos hp.pos x.e k)
    rw [←caLocal_step hp]
    exact mul_le_mul_of_nonneg_right (H _) hh.le
  · intro h
    cases k with
    | zero => omega
    | succ j =>
      apply (Real.rpow_le_rpow_left_iff hp1).mp
      rw [caThreshold_rpow hp (Nat.succ_pos _)]
      apply le_of_mul_le_mul_left _ (caLocal_pos hp.pos x.e j)
      rw [←caLocal_step hp]
      exact mul_le_mul_of_nonneg_right (H _) hh.le

def goodExponent (x : PPInput) (b c p k : ℕ) : Bool :=
  if p = x.q then decide (k = x.a-1) else
    decide ((powerSum p (k+1)+1)^b < p * powerSum p (k+1)^b ∧
      (k = 0 ∨ p * powerSum p k ^ c < (powerSum p k + 1)^c))

theorem evalLeast (x : PPInput) (b c : ℕ)
    (hlo : x.q * powerSum x.q x.a ^ b < (powerSum x.q x.a + 1)^b)
    (hhi : (powerSum x.q x.a + 1)^c < x.q * powerSum x.q x.a ^ c)
    (f : ℕ → ℕ) (hf : ∀ p ∈ primesBelow x.val, goodExponent x b c p (f p) = true) :
    leastL x = ∏ p ∈ primesBelow x.val, p ^ f p := by
  have hs := (leastL_spec x).2.2
  have hcov : (leastL x).primeFactors ⊆ primesBelow x.val := by
    intro p hp
    have h1 : leastL x ≠ 1 := by intro h; simp [h] at hp
    obtain ⟨r,hr⟩ := hasClassicalStructure _ hs.1 h1
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact mem_primesBelow.mpr ⟨lt_of_le_of_lt
      (hr.largest _ hpp (Nat.dvd_of_mem_primeFactors hp))
      (hr.primePower_cutoff x.prime x.pos hs.2),hpp⟩
  have H : ∀ p ∈ primesBelow x.val, (leastL x).factorization p = f p := by
    intro p hp
    have h := hf p hp
    have hpp := (mem_primesBelow.mp hp).2
    by_cases he : p=x.q
    · subst p
      simp only [goodExponent,ite_true,decide_eq_true_eq] at h
      exact (leastL_spec x).2.1.trans h.symm
    simp only [goodExponent,ite_eq_right he,decide_eq_true_eq] at h
    obtain ⟨h1,h2⟩ := localBounds x hpp
    apply le_antisymm
    · by_contra! hh
      have h3 := (h2 (by omega)).trans (threshold_anti hpp (Nat.succ_pos _) hh)
      have h4 := (cutoffTest hpp (Nat.succ_pos _)).2.mpr h.1
      exact ((cutoffTest x.prime x.pos).1.mpr hlo).not_ge
        ((mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg b)).trans h4.le)
    · by_contra! hh
      have h3 := (threshold_anti hpp (Nat.succ_pos _) hh).trans h1
      have h4 := (cutoffTest hpp (by omega : 1 ≤ f p)).1.mpr (h.2.resolve_left (by omega))
      exact h4.not_ge ((mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg c)).trans
        ((cutoffTest x.prime x.pos).2.mpr hhi).le)
  calc
    _ = ∏ p ∈ (leastL x).primeFactors, p ^ (leastL x).factorization p :=
      Nat.prod_primeFactors_pow_factorization hs.1.pos.ne'
    _ = ∏ p ∈ primesBelow x.val, p ^ (leastL x).factorization p := by
      apply prod_subset hcov
      intro p hp hnot
      have hnd : ¬ p ∣ leastL x := fun hd => hnot (Nat.mem_primeFactors.mpr
        ⟨(mem_primesBelow.mp hp).2,hd,hs.1.pos.ne'⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd,pow_zero]
    _ = _ := prod_congr rfl fun p hp => by rw [H p hp]

theorem leastL_3_2 : leastL ⟨3,2,by decide,by decide⟩ = 120 := by
  refine (evalLeast ⟨3,2,by decide,by decide⟩ 14 11
    (by decide +kernel) (by decide +kernel) (fun p => if p=2 then 3 else if p≤5 then 1 else 0) (by decide +kernel)).trans ?_
  decide +kernel

theorem leastL_3_4 : leastL ⟨3,4,by decide,by decide⟩ = 2021649740510400 := by
  refine (evalLeast ⟨3,4,by decide,by decide⟩ 133 110
    (by decide +kernel) (by decide +kernel) (fun p => if p=2 then 6 else if p=3 then 3 else if p≤7 then 2 else if p≤31 then 1 else 0) (by decide +kernel)).trans ?_
  decide +kernel

theorem leastL_23_1 : leastL ⟨23,1,by decide,by decide⟩ = 6983776800 := by
  refine (evalLeast ⟨23,1,by decide,by decide⟩ 74 58
    (by decide +kernel) (by decide +kernel) (fun p => if p=2 then 5 else if p=3 then 3 else if p=5 then 2 else 1) (by decide +kernel)).trans ?_
  decide +kernel

end SuperabundantBounds
