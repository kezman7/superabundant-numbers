module
public import SuperabundantBounds.Refinements

@[expose] public section
namespace SuperabundantBounds
open Finset

theorem natLog_eq_natFloor_log_ratio (r x : ℕ) :
    Nat.log r x = ⌊Real.log (x : ℝ) / Real.log (r : ℝ)⌋₊ := by
  simpa [Real.logb] using (Real.natFloor_logb_natCast r x).symm

theorem strict_exponent_cap_iff {r X e : ℕ} (hr : 1 < r) (hX : 1 < X) :
    e ≤ Nat.log r (X-1) ↔ r ^ e < X := by
  rw [Nat.le_log_iff_pow_le hr (by omega)]
  omega

theorem H_eq_prime_product (p : ℕ) :
    H p = ∏ r ∈ insert p (primesBelow p),
      r ^ (if r = p then 1 else Nat.log r (p ^ 3-1)) := by
  have hpnot : p ∉ primesBelow p := by simp [mem_primesBelow]
  rw [Finset.prod_insert hpnot]
  simp only [ite_true, pow_one, H]
  congr 1
  apply Finset.prod_congr rfl
  intro r hr
  have hne : r ≠ p := by have := (mem_primesBelow.1 hr).1; omega
  simp [hne]

theorem H_dvd_H {a b : ℕ} (ha : a.Prime) (hab : a ≤ b) : H a ∣ H b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact dvd_rfl
  · let P := insert a (primesBelow a)
    let c : ℕ → ℕ := fun r => if r = a then 1 else Nat.log r (a ^ 3-1)
    have hs : P ⊆ primesBelow b := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact mem_primesBelow.2 ⟨hlt, ha⟩
      · exact mem_primesBelow.2 ⟨(mem_primesBelow.1 hr).1.trans hlt,
          (mem_primesBelow.1 hr).2⟩
    have hc : ∀ r ∈ P, c r ≤ Nat.log r (b ^ 3-1) := by
      intro r hr
      by_cases heq : r = a
      · subst r
        have hb1 : 1 ≤ b := ha.one_le.trans hab
        have hbpow : b ≤ b ^ 3 := le_self_pow hb1 (by decide)
        have hh : a ^ 1 ≤ b ^ 3-1 := by simp only [pow_one]; omega
        simpa [c] using Nat.le_log_of_pow_le ha.one_lt hh
      · have hpow : a ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left hab 3
        simpa [c, heq] using
          (Nat.log_mono_right (b := r) (Nat.sub_le_sub_right hpow 1))
    have hdiv : (∏ r ∈ P, r ^ c r) ∣
        ∏ r ∈ primesBelow b, r ^ Nat.log r (b ^ 3-1) :=
      dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ (fun r hr => Nat.pow_dvd_pow r (hc r hr)))
        (Finset.prod_dvd_prod_of_subset _ _ _ hs)
    rw [H_eq_prime_product a]
    exact dvd_trans hdiv (dvd_mul_left _ _)

theorem H_mono_on_primes {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≤ b) :
    H a ≤ H b := by
  exact Nat.le_of_dvd
    (mul_pos hb.pos (prime_product_pos _ _ (fun r hr => (mem_primesBelow.1 hr).2)))
    (H_dvd_H ha hab)

def predecessor (q : ℕ) (hq : 3 ≤ q) : ℕ :=
  (primesBelow q).max' ⟨2, mem_primesBelow.2 ⟨by omega, Nat.prime_two⟩⟩

theorem predecessor_mem (q : ℕ) (hq : 3 ≤ q) : predecessor q hq ∈ primesBelow q :=
  Finset.max'_mem _ _

theorem predecessor_largest (q : ℕ) (hq : 3 ≤ q) {r : ℕ} (hr : r ∈ primesBelow q) :
    r ≤ predecessor q hq := Finset.le_max' _ _ hr

theorem sup_H_eq_H_predecessor (q : ℕ) (hq : 3 ≤ q) :
    (primesBelow q).sup H = H (predecessor q hq) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro r hr
    exact H_mono_on_primes (mem_primesBelow.1 hr).2
      (mem_primesBelow.1 (predecessor_mem q hq)).2 (predecessor_largest q hq hr)
  · exact Finset.le_sup (predecessor_mem q hq)

/-- Identifies the finite-maximum implementation with W in the paper. -/
theorem W_eq_paper_envelope (q : ℕ) (hq : 3 ≤ q) :
    W q = max 4 (H (predecessor q hq)) := by
  have h2q : 2 < q := by omega
  unfold W
  rw [sup_H_eq_H_predecessor q hq, ite_eq_left h2q]
  by_cases h3q : 3 < q
  · have h3mem : 3 ∈ primesBelow q := mem_primesBelow.2 ⟨h3q, Nat.prime_three⟩
    have hp := (mem_primesBelow.1 (predecessor_mem q hq)).2
    have hh := H_mono_on_primes Nat.prime_three hp (predecessor_largest q hq h3mem)
    have hH3 : H 3 = 48 := by decide
    rw [hH3] at hh
    rw [ite_eq_left h3q]
    omega
  · rw [ite_eq_right h3q]
    omega

theorem W_two : W 2 = 1 := by decide

theorem H_le_scalar {p : ℕ} (hp : p.Prime) :
    H p ≤ p ^ (3 * (primesBelow p).card + 1) := by
  have hcube : 1 < p ^ 3 := Nat.one_lt_pow (by decide) hp.one_lt
  have hprod : (∏ r ∈ primesBelow p, r ^ Nat.log r (p ^ 3-1)) ≤
      ∏ _r ∈ primesBelow p, p ^ 3 := by
    apply Finset.prod_le_prod
    intro r _
    exact (Nat.pow_log_le_self r (by omega : p ^ 3-1 ≠ 0)).trans (Nat.sub_le _ _)
  unfold H
  calc
    p * (∏ r ∈ primesBelow p, r ^ Nat.log r (p ^ 3-1))
        ≤ p * (∏ _r ∈ primesBelow p, p ^ 3) := Nat.mul_le_mul_left p hprod
    _ = p ^ (3 * (primesBelow p).card + 1) := by
      simp only [Finset.prod_const, ← pow_mul, pow_add, pow_one]
      ring

/-- The scalar form of Proposition 2.5, including both exceptional integers.
For prime p, 3 * #(primes < p) + 1 = 3*pi(p)-2.
-/
theorem size_scalar_all_cases {n p : ℕ} (h : PrimeStructure n p) :
    n ≤ max 4 (p ^ (3 * (primesBelow p).card + 1)) := by
  by_cases h4 : n = 4
  · subst n
    exact le_max_left _ _
  · by_cases h36 : n = 36
    · have h3p : 3 ≤ p := h.largest 3 Nat.prime_three (by simp [h36])
      have hmem : 2 ∈ primesBelow p := mem_primesBelow.2 ⟨by omega, Nat.prime_two⟩
      have hcard : 1 ≤ (primesBelow p).card := Finset.card_pos.mpr ⟨2, hmem⟩
      have hpow1 : 3 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left h3p 4
      have hpow2 : p ^ 4 ≤ p ^ (3 * (primesBelow p).card+1) :=
        Nat.pow_le_pow_right h.prime.pos (by omega)
      norm_num at hpow1
      subst n
      omega
    · exact (size_le_H h h4 h36).trans ((H_le_scalar h.prime).trans (le_max_right _ _))

end SuperabundantBounds
