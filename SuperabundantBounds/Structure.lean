module
public import SuperabundantBounds.Core

/-!
# Explicit classical inputs

`PrimeStructure n p` is a certificate containing the classical exponent
properties from Propositions 2.1--2.4 of the revised paper. No inhabitant
for an arbitrary superabundant integer is postulated in this project.

Thus a theorem with argument `h : PrimeStructure n p` is conditional on
these classical properties. `HasClassicalStructure` names this missing
bridge explicitly. There are no new axioms declared here.
-/

@[expose] public section
namespace SuperabundantBounds

abbrev valuation (n r : ℕ) : ℕ := n.factorization r

structure PrimeStructure (n p : ℕ) : Prop where
  positive : 0 < n
  prime : p.Prime
  divides : p ∣ n
  largest : ∀ r, r.Prime → r ∣ n → r ≤ p
  ordered : ∀ q r, q.Prime → r.Prime → q < r → r ∣ n →
    valuation n r ≤ valuation n q
  distanceUpper : ∀ q r, q.Prime → r.Prime → q < r → q ∣ n → r ∣ n →
    Nat.log r (q ^ valuation n q) ≤ valuation n r + 1
  distanceLower : ∀ q r, q.Prime → r.Prime → q < r → q ∣ n → r ∣ n →
    valuation n r ≤ Nat.log r (q ^ valuation n q) + 1
  terminal : n ≠ 4 → n ≠ 36 → valuation n p = 1
  twoBound : ∀ r, r.Prime → r ∣ n →
    r ^ valuation n r < 2 ^ (valuation n 2 + 2)
  lowerExponent : ∀ r, r.Prime → r ∣ n →
    Nat.log r p ≤ valuation n r

def HasClassicalStructure : Prop :=
  ∀ n, Superabundant n → n ≠ 1 → ∃ p, PrimeStructure n p

theorem PrimeStructure.no_gap {n p r : ℕ} (h : PrimeStructure n p)
    (hr : r.Prime) (hrp : r ≤ p) : r ∣ n := by
  rcases eq_or_lt_of_le hrp with heq | hlt
  · simpa [heq] using h.divides
  · have hk := h.ordered r p hr h.prime hlt h.divides
    have hp : 1 ≤ valuation n p :=
      h.prime.factorization_pos_of_dvd (Nat.ne_of_gt h.positive) h.divides
    exact (hr.dvd_iff_one_le_factorization (Nat.ne_of_gt h.positive)).2 (hp.trans hk)

theorem PrimeStructure.missing_prime_cutoff {n p q : ℕ} (h : PrimeStructure n p)
    (hq : q.Prime) (hqn : ¬q ∣ n) : p < q := by
  by_contra hlt
  exact hqn (h.no_gap hq (Nat.le_of_not_gt hlt))

theorem PrimeStructure.primePower_cutoff {n p q a : ℕ} (h : PrimeStructure n p)
    (hq : q.Prime) (ha : 1 ≤ a) (hmissing : ¬q ^ a ∣ n) : p < q ^ a := by
  by_cases hqn : q ∣ n
  · have hk : valuation n q < a := by
      exact Nat.lt_of_not_ge (fun hh => hmissing
        ((hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.positive)).2 hh))
    have hl := h.lowerExponent q hq hqn
    exact (Nat.log_lt_iff_lt_pow hq.one_lt h.prime.ne_zero).1 (hl.trans_lt hk)
  · have hpq := h.missing_prime_cutoff hq hqn
    have hqpow : q ≤ q ^ a := le_self_pow hq.one_le (by omega)
    exact hpq.trans_le hqpow

theorem PrimeStructure.factor_pow_lt_cube {n p r : ℕ} (h : PrimeStructure n p)
    (h4 : n ≠ 4) (h36 : n ≠ 36) (hr : r.Prime) (hrn : r ∣ n)
    (hrp : r < p) : r ^ valuation n r < p ^ 3 := by
  have hh := h.distanceUpper r p hr h.prime hrp hrn h.divides
  rw [h.terminal h4 h36] at hh
  exact (Nat.log_lt_iff_lt_pow h.prime.one_lt
    (pow_ne_zero _ hr.ne_zero)).1 (by omega)

theorem PrimeStructure.ordered_missing_power {n p q r a : ℕ}
    (h : PrimeStructure n p) (hq : q.Prime) (hr : r.Prime) (hqr : q < r)
    (hrn : r ∣ n) (hmissing : ¬q ^ a ∣ n) : valuation n r < a := by
  have hh := h.ordered q r hq hr hqr hrn
  have hqa : valuation n q < a := Nat.lt_of_not_ge (fun hh => hmissing
    ((hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt h.positive)).2 hh))
  exact hh.trans_lt hqa

theorem exceptional_primePower_dominance (classicalStructure : HasClassicalStructure)
    {q r a b : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q < r)
    (hab : a ≤ b) : exceptional (q ^ a) ⊆ exceptional (r ^ b) := by
  rintro n ⟨hn, hqn⟩
  refine ⟨hn, fun hrbn => ?_⟩
  by_cases hn1 : n = 1
  · subst n
    have hqone : q ^ a ∣ 1 := by
      have hb0 : b = 0 := by
        by_contra hb
        have : r ≤ 1 := (le_self_pow hr.one_le hb).trans (Nat.le_of_dvd (by decide) hrbn)
        have hr2 := hr.two_le
        omega
      have ha0 : a = 0 := by omega
      simp [ha0]
    exact hqn hqone
  · obtain ⟨p, hs⟩ := classicalStructure n hn hn1
    have hb : b ≤ valuation n r :=
      (hr.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn.pos)).1 hrbn
    by_cases hb0 : b = 0
    · have ha0 : a = 0 := by omega
      exact hqn (by simp [ha0])
    · have hrn : r ∣ n := (hr.dvd_iff_one_le_factorization (Nat.ne_of_gt hn.pos)).2
        (by change 1 ≤ valuation n r; omega)
      have hh := hs.ordered q r hq hr hqr hrn
      exact hqn ((hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn.pos)).2
        (hab.trans (hb.trans hh)))

end SuperabundantBounds
