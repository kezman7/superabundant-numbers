module
public import SuperabundantBounds.Structure

/-!
# Integer-product upper bounds

The integer caps implement strict inequalities exactly. For example,
`Nat.log r (q^(a+1)-1)` is the largest e with r^e < q^(a+1).
The upper-bound theorems take `PrimeStructure` explicitly as an argument.
-/

@[expose] public section
namespace SuperabundantBounds
open Finset

def primesBelow (x : ℕ) : Finset ℕ := (range x).filter Nat.Prime

theorem mem_primesBelow {r x : ℕ} : r ∈ primesBelow x ↔ r < x ∧ r.Prime := by
  simp [primesBelow]

def exponentCap (q a r : ℕ) : ℕ :=
  if r < q then Nat.log r (q ^ (a+1)-1)
  else if r = q then a-1
  else min (a-1) (1 + Nat.log r (q ^ (a-1)))

def V (q a : ℕ) : ℕ := ∏ r ∈ primesBelow (q ^ a), r ^ exponentCap q a r

def H (p : ℕ) : ℕ := p * ∏ r ∈ primesBelow p, r ^ Nat.log r (p ^ 3-1)

/-- Finite maximum version of the absent-prime envelope. -/
def W (q : ℕ) : ℕ :=
  max 1 (max (if 2 < q then 4 else 0)
    (max (if 3 < q then 36 else 0) ((primesBelow q).sup H)))

def U (q a : ℕ) : ℕ := if a = 1 then W q else max (W q) (V q a)

theorem prime_product_pos (P : Finset ℕ) (c : ℕ → ℕ)
    (hp : ∀ r ∈ P, r.Prime) : 0 < ∏ r ∈ P, r ^ c r := by
  exact Finset.prod_pos (fun r hr => pow_pos (hp r hr).pos _)

theorem dvd_prime_product_of_caps {n : ℕ} (hn : n ≠ 0)
    (P : Finset ℕ) (c : ℕ → ℕ) (hsupport : n.primeFactors ⊆ P)
    (hcaps : ∀ r ∈ n.primeFactors, valuation n r ≤ c r) :
    n ∣ ∏ r ∈ P, r ^ c r := by
  rw [Nat.prod_primeFactors_pow_factorization hn]
  exact dvd_trans
    (Finset.prod_dvd_prod_of_dvd _ _ (fun r hr => Nat.pow_dvd_pow r (hcaps r hr)))
    (Finset.prod_dvd_prod_of_subset _ _ _ hsupport)

theorem exponentCap_bound {n p q a r : ℕ} (h : PrimeStructure n p)
    (hq : q.Prime) (ha : 2 ≤ a) (hqn : q ∣ n) (hmissing : ¬q ^ a ∣ n)
    (hr : r.Prime) (hrn : r ∣ n) : valuation n r ≤ exponentCap q a r := by
  have hka : valuation n q ≤ a-1 := by
    have hh : valuation n q < a := Nat.lt_of_not_ge (fun hh => hmissing
      ((hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.positive)).2 hh))
    omega
  unfold exponentCap
  split_ifs with hrq heq
  · have hh := h.distanceUpper r q hr hq hrq hrn hqn
    have hh' : Nat.log q (r ^ valuation n r) < a+1 := by omega
    have hp : r ^ valuation n r < q ^ (a+1) :=
      (Nat.log_lt_iff_lt_pow hq.one_lt (pow_ne_zero _ hr.ne_zero)).1 hh'
    apply Nat.le_log_of_pow_le hr.one_lt
    omega
  · simpa [heq] using hka
  · have hqr : q < r := by omega
    have horder := h.ordered q r hq hr hqr hrn
    have hdist := h.distanceLower q r hq hr hqr hqn hrn
    have hpow : q ^ valuation n q ≤ q ^ (a-1) := Nat.pow_le_pow_right hq.pos hka
    have hlog := Nat.log_mono_right (b := r) hpow
    exact le_min (horder.trans hka) (by omega)

theorem divides_V_of_structure {n p q a : ℕ} (h : PrimeStructure n p)
    (hq : q.Prime) (ha : 2 ≤ a) (hqn : q ∣ n) (hmissing : ¬q ^ a ∣ n) : n ∣ V q a := by
  apply dvd_prime_product_of_caps (Nat.ne_of_gt h.positive)
  · intro r hr
    have hrr := Nat.prime_of_mem_primeFactors hr
    have hrn := Nat.dvd_of_mem_primeFactors hr
    exact mem_primesBelow.2 ⟨(h.largest r hrr hrn).trans_lt
      (h.primePower_cutoff hq (by omega) hmissing), hrr⟩
  · intro r hr
    exact exponentCap_bound h hq ha hqn hmissing
      (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)

theorem le_V_of_structure {n p q a : ℕ} (h : PrimeStructure n p)
    (hq : q.Prime) (ha : 2 ≤ a) (hqn : q ∣ n) (hmissing : ¬q ^ a ∣ n) : n ≤ V q a := by
  apply Nat.le_of_dvd
  · exact prime_product_pos _ _ (fun r hr => (mem_primesBelow.1 hr).2)
  · exact divides_V_of_structure h hq ha hqn hmissing

theorem size_le_H {n p : ℕ} (h : PrimeStructure n p)
    (h4 : n ≠ 4) (h36 : n ≠ 36) : n ≤ H p := by
  let c : ℕ → ℕ := fun r => if r = p then 1 else Nat.log r (p ^ 3-1)
  have hprod : n ∣ ∏ r ∈ insert p (primesBelow p), r ^ c r := by
    apply dvd_prime_product_of_caps (Nat.ne_of_gt h.positive)
    · intro r hr
      have hrp := h.largest r (Nat.prime_of_mem_primeFactors hr)
        (Nat.dvd_of_mem_primeFactors hr)
      by_cases heq : r = p
      · exact Finset.mem_insert.mpr (Or.inl heq)
      · exact Finset.mem_insert.mpr (Or.inr (mem_primesBelow.2
          ⟨by omega, Nat.prime_of_mem_primeFactors hr⟩))
    · intro r hr
      by_cases heq : r = p
      · simp [c, heq, h.terminal h4 h36]
      · have hrr := Nat.prime_of_mem_primeFactors hr
        have hrn := Nat.dvd_of_mem_primeFactors hr
        have hrp := h.largest r hrr hrn
        have hlt := h.factor_pow_lt_cube h4 h36 hrr hrn (by omega)
        simp only [c, ite_eq_right heq]
        exact Nat.le_log_of_pow_le hrr.one_lt (by omega)
  have hpnot : p ∉ primesBelow p := by simp [mem_primesBelow]
  have heq : (∏ r ∈ insert p (primesBelow p), r ^ c r) = H p := by
    rw [Finset.prod_insert hpnot]
    simp only [c, ite_eq_left rfl, pow_one, H]
    congr 1
    apply Finset.prod_congr rfl
    intro r hr
    have hne : r ≠ p := by have := (mem_primesBelow.1 hr).1; omega
    simp [hne]
  rw [heq] at hprod
  exact Nat.le_of_dvd
    (mul_pos h.prime.pos (prime_product_pos _ _ (fun r hr => (mem_primesBelow.1 hr).2)))
    hprod

theorem missing_prime_le_W {n p q : ℕ} (h : PrimeStructure n p)
    (hq : q.Prime) (hqn : ¬q ∣ n) : n ≤ W q := by
  have hpq := h.missing_prime_cutoff hq hqn
  by_cases h4 : n = 4
  · have hqgt : 2 < q := by
      by_contra hnot
      have hqeq : q = 2 := by have := hq.two_le; omega
      exact hqn (by simp [hqeq, h4])
    simp only [W, ite_eq_left hqgt]
    omega
  · by_cases h36 : n = 36
    · have hqgt : 3 < q := by
        have hh := hq.two_le
        by_contra hnot
        have hqcases : q = 2 ∨ q = 3 := by omega
        rcases hqcases with rfl | rfl <;> exact hqn (by simp [h36])
      have hw : 36 ≤ W q := by unfold W; rw [ite_eq_left hqgt]; omega
      simpa [h36] using hw
    · have hh := size_le_H h h4 h36
      have hp_mem := mem_primesBelow.2 ⟨hpq, h.prime⟩
      have hsup : H p ≤ (primesBelow q).sup H := Finset.le_sup hp_mem
      unfold W
      omega

theorem primePower_upper_bound {n p q a : ℕ} (h : PrimeStructure n p)
    (hq : q.Prime) (ha : 1 ≤ a) (hmissing : ¬q ^ a ∣ n) : n ≤ U q a := by
  by_cases ha1 : a = 1
  · have hqn : ¬q ∣ n := by simpa [ha1] using hmissing
    simpa [U, ha1] using missing_prime_le_W h hq hqn
  · have ha2 : 2 ≤ a := by omega
    simp only [U, ite_eq_right ha1]
    by_cases hqn : q ∣ n
    · exact (le_V_of_structure h hq ha2 hqn hmissing).trans (le_max_right _ _)
    · exact (missing_prime_le_W h hq hqn).trans (le_max_left _ _)

theorem exceptional_primePower_upper (classicalStructure : HasClassicalStructure)
    {q a n : ℕ} (hq : q.Prime) (ha : 1 ≤ a) (hn : n ∈ exceptional (q ^ a)) :
    n ≤ U q a := by
  by_cases hn1 : n = 1
  · have hw : 1 ≤ W q := by unfold W; omega
    subst n
    unfold U
    split_ifs <;> omega
  · obtain ⟨p, hs⟩ := classicalStructure n hn.1 hn1
    exact primePower_upper_bound hs hq ha hn.2

theorem finite_exceptional_primePower (classicalStructure : HasClassicalStructure)
    {q a : ℕ} (hq : q.Prime) (ha : 1 ≤ a) : (exceptional (q ^ a)).Finite := by
  exact finite_exceptional_of_bound
    (fun _ hn => exceptional_primePower_upper classicalStructure hq ha hn)

end SuperabundantBounds
