module
public import SuperabundantBounds.UpperBounds

@[expose] public section
namespace SuperabundantBounds
open Finset

def E (q a : ℕ) : ℕ := if q = 2 then a-1 else Nat.log 2 (q ^ (a+1)-1)

def refinedExponentCap (q a r : ℕ) : ℕ :=
  if r = q then a-1 else
    min (exponentCap q a r) (min (E q a) (Nat.log r (2 ^ (E q a+2)-1)))

def Vhat (q a : ℕ) : ℕ :=
  ∏ r ∈ primesBelow (q ^ a), r ^ refinedExponentCap q a r

def Uhat (q a : ℕ) : ℕ := if a = 1 then W q else max (W q) (Vhat q a)

theorem E_bound {n p q a : ℕ} (h : PrimeStructure n p) (hq : q.Prime)
    (ha : 2 ≤ a) (hqn : q ∣ n) (hmissing : ¬q ^ a ∣ n) : valuation n 2 ≤ E q a := by
  have hqexp : valuation n q < a := Nat.lt_of_not_ge (fun hh => hmissing
    ((hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.positive)).2 hh))
  by_cases hq2 : q = 2
  · subst q
    change valuation n 2 ≤ a-1
    omega
  · have h2q : 2 < q := by have := hq.two_le; omega
    have h2n := h.no_gap Nat.prime_two (hq.two_le.trans (h.largest q hq hqn))
    have hc := exponentCap_bound h hq ha hqn hmissing Nat.prime_two h2n
    simpa [E, hq2, exponentCap, h2q] using hc

theorem refinedExponentCap_bound {n p q a r : ℕ} (h : PrimeStructure n p)
    (hq : q.Prime) (ha : 2 ≤ a) (hqn : q ∣ n) (hmissing : ¬q ^ a ∣ n)
    (hr : r.Prime) (hrn : r ∣ n) : valuation n r ≤ refinedExponentCap q a r := by
  have hc := exponentCap_bound h hq ha hqn hmissing hr hrn
  by_cases hrq : r = q
  · subst r
    simpa [refinedExponentCap, exponentCap] using hc
  · have hE := E_bound h hq ha hqn hmissing
    have horder : valuation n r ≤ valuation n 2 := by
      rcases eq_or_lt_of_le hr.two_le with heq | hlt
      · simp [← heq]
      · exact h.ordered 2 r Nat.prime_two hr hlt hrn
    have hpow := h.twoBound r hr hrn
    have hpowE : 2 ^ (valuation n 2+2) ≤ 2 ^ (E q a+2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hlog : valuation n r ≤ Nat.log r (2 ^ (E q a+2)-1) :=
      Nat.le_log_of_pow_le hr.one_lt (by omega)
    simp only [refinedExponentCap, ite_eq_right hrq]
    exact le_min hc (le_min (horder.trans hE) hlog)

theorem divides_Vhat_of_structure {n p q a : ℕ} (h : PrimeStructure n p)
    (hq : q.Prime) (ha : 2 ≤ a) (hqn : q ∣ n) (hmissing : ¬q ^ a ∣ n) : n ∣ Vhat q a := by
  apply dvd_prime_product_of_caps (Nat.ne_of_gt h.positive)
  · intro r hr
    have hrr := Nat.prime_of_mem_primeFactors hr
    exact mem_primesBelow.2 ⟨(h.largest r hrr (Nat.dvd_of_mem_primeFactors hr)).trans_lt
      (h.primePower_cutoff hq (by omega) hmissing), hrr⟩
  · intro r hr
    exact refinedExponentCap_bound h hq ha hqn hmissing
      (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)

theorem primePower_refined_upper {n p q a : ℕ} (h : PrimeStructure n p)
    (hq : q.Prime) (ha : 1 ≤ a) (hmissing : ¬q ^ a ∣ n) : n ≤ Uhat q a := by
  by_cases ha1 : a = 1
  · have hqn : ¬q ∣ n := by simpa [ha1] using hmissing
    simpa [Uhat, ha1] using missing_prime_le_W h hq hqn
  · simp only [Uhat, ite_eq_right ha1]
    by_cases hqn : q ∣ n
    · apply le_trans _ (le_max_right _ _)
      apply Nat.le_of_dvd
      · exact prime_product_pos _ _ (fun r hr => (mem_primesBelow.1 hr).2)
      · exact divides_Vhat_of_structure h hq (by omega) hqn hmissing
    · exact (missing_prime_le_W h hq hqn).trans (le_max_left _ _)

theorem exceptional_primePower_refined (classicalStructure : HasClassicalStructure)
    {q a n : ℕ} (hq : q.Prime) (ha : 1 ≤ a) (hn : n ∈ exceptional (q ^ a)) :
    n ≤ Uhat q a := by
  by_cases hn1 : n = 1
  · have hw : 1 ≤ W q := by unfold W; omega
    subst n
    unfold Uhat
    split_ifs <;> omega
  · obtain ⟨p, hs⟩ := classicalStructure n hn.1 hn1
    exact primePower_refined_upper hs hq ha hn.2

theorem factorization_pos_of_primeFactor {d q : ℕ} (hd : d ≠ 0)
    (hq : q ∈ d.primeFactors) : 1 ≤ d.factorization q := by
  exact (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hd
    (Nat.dvd_of_mem_primeFactors hq)

theorem general_upper_bound (classicalStructure : HasClassicalStructure)
    {d n : ℕ} (hd : d ≠ 0) (hn : n ∈ exceptional d) :
    n ≤ d.primeFactors.sup (fun q => Uhat q (valuation d q)) := by
  apply primePower_bound_implies_general hd _ _ n hn
  intro q hq m hm
  exact exceptional_primePower_refined classicalStructure (Nat.prime_of_mem_primeFactors hq)
    (factorization_pos_of_primeFactor hd hq) hm

theorem finite_exceptional_general (classicalStructure : HasClassicalStructure)
    {d : ℕ} (hd : d ≠ 0) : (exceptional d).Finite :=
  finite_exceptional_of_bound (fun _ hn => general_upper_bound classicalStructure hd hn)

theorem M_upper_bound (classicalStructure : HasClassicalStructure)
    {d : ℕ} (hd : 2 ≤ d) : M d ≤ d.primeFactors.sup (fun q => Uhat q (valuation d q)) := by
  have hd0 : d ≠ 0 := by omega
  exact general_upper_bound classicalStructure hd0
    (M_isGreatest hd (finite_exceptional_general classicalStructure hd0)).1

theorem M_primePower_reduction (classicalStructure : HasClassicalStructure)
    {d : ℕ} (hd : 2 ≤ d) :
    M d = d.primeFactors.sup (fun q => M (q ^ valuation d q)) := by
  have hd0 : d ≠ 0 := by omega
  apply max_primePower_reduction hd (finite_exceptional_general classicalStructure hd0)
  intro q hq
  have hp := Nat.prime_of_mem_primeFactors hq
  have ha : 1 ≤ valuation d q := factorization_pos_of_primeFactor hd0 hq
  have hpow : 2 ≤ q ^ valuation d q := by
    have hh := le_self_pow hp.one_le (by omega : valuation d q ≠ 0)
    exact hp.two_le.trans hh
  exact M_isGreatest hpow (finite_exceptional_general classicalStructure
    (pow_ne_zero _ hp.ne_zero))

theorem exceptional_squarefree (classicalStructure : HasClassicalStructure)
    {d P : ℕ} (hd : d ≠ 0) (hsq : Squarefree d) (hP : P ∈ d.primeFactors)
    (hmax : ∀ q ∈ d.primeFactors, q ≤ P) : exceptional d = exceptional P := by
  apply Set.Subset.antisymm
  · intro n hn
    obtain ⟨q, hq, hnq⟩ := (exceptional_primePower_iff hd).1 hn
    have ha1 : valuation d q = 1 := by
      have hlow : 1 ≤ valuation d q := factorization_pos_of_primeFactor hd hq
      have hupp : valuation d q ≤ 1 := (Nat.squarefree_iff_factorization_le_one hd).1 hsq q
      omega
    have hmem : n ∈ exceptional q := by simpa [ha1] using hnq
    rcases eq_or_lt_of_le (hmax q hq) with heq | hlt
    · simpa [heq] using hmem
    · simpa using exceptional_primePower_dominance classicalStructure
        (a := 1) (b := 1) (Nat.prime_of_mem_primeFactors hq)
        (Nat.prime_of_mem_primeFactors hP) hlt le_rfl (by simpa using hmem)
  · exact exceptional_mono (Nat.dvd_of_mem_primeFactors hP)

end SuperabundantBounds
