module
public import SuperabundantBounds.UpperBounds

/-!
# Lower bounds and the CA-to-SA implication

The implication from a genuine global CA maximizer to superabundance is
unconditional. Existence of the special maximizer at epsilon=f(q,a), and
its prescribed q-adic exponent, are NOT asserted as axioms: the witness
Those properties are explicit arguments of the witness theorem.
-/

@[expose] public section
namespace SuperabundantBounds
open Finset

def IsCAMaximizer (ε : ℝ) (N : ℕ) : Prop :=
  0 < N ∧ ∀ m : ℕ, 0 < m →
    (sigma m : ℝ) / (m : ℝ) ^ (1+ε) ≤ (sigma N : ℝ) / (N : ℝ) ^ (1+ε)

noncomputable def caThreshold (q a : ℕ) : ℝ :=
  Real.log (1 + 1 / ∑ j ∈ Finset.Icc 1 a, (q : ℝ) ^ j) / Real.log (q : ℝ)

theorem caThreshold_pos {q a : ℕ} (hq : q.Prime) (ha : 1 ≤ a) : 0 < caThreshold q a := by
  have hsum : (q : ℝ) ^ 1 ≤ ∑ j ∈ Finset.Icc 1 a, (q : ℝ) ^ j :=
    Finset.single_le_sum (fun j _ => pow_nonneg (Nat.cast_nonneg q) j)
      (by simp [ha])
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hsum' : (q : ℝ) ≤ ∑ j ∈ Finset.Icc 1 a, (q : ℝ) ^ j := by simpa using hsum
  have hsumpos : (0 : ℝ) < ∑ j ∈ Finset.Icc 1 a, (q : ℝ) ^ j := by
    exact lt_of_lt_of_le hqR hsum'
  have hlogpos : 0 < Real.log (1 + 1 / ∑ j ∈ Finset.Icc 1 a, (q : ℝ) ^ j) :=
    Real.log_pos (by have := one_div_pos.mpr hsumpos; linarith)
  exact div_pos hlogpos (Real.log_pos (by exact_mod_cast hq.one_lt))

theorem ca_maximizer_superabundant {ε : ℝ} {N : ℕ}
    (hε : 0 < ε) (hN : IsCAMaximizer ε N) : Superabundant N := by
  refine ⟨hN.1, fun m hmrange hm => ?_⟩
  have hmN : m < N := Finset.mem_range.mp hmrange
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN.1
  have hmnR : (m : ℝ) < N := by exact_mod_cast hmN
  have hsN : (0 : ℝ) < sigma N := by exact_mod_cast sigma_pos hN.1
  have hpow : (m : ℝ) ^ ε < (N : ℝ) ^ ε :=
    Real.rpow_lt_rpow hmR.le hmnR hε
  have hmax := (div_le_div_iff₀ (Real.rpow_pos_of_pos hmR (1+ε))
    (Real.rpow_pos_of_pos hNR (1+ε))).1 (hN.2 m hm)
  rw [Real.rpow_add hNR, Real.rpow_add hmR, Real.rpow_one, Real.rpow_one] at hmax
  have hstrict : (sigma N : ℝ) * ((m : ℝ) * (m : ℝ) ^ ε) <
      (sigma N : ℝ) * ((m : ℝ) * (N : ℝ) ^ ε) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hpow hmR) hsN
  have hfinal : ((sigma m : ℝ) * N) * (N : ℝ) ^ ε <
      ((sigma N : ℝ) * m) * (N : ℝ) ^ ε := by
    nlinarith only [hmax, hstrict]
  have hcross := (mul_lt_mul_iff_of_pos_right (Real.rpow_pos_of_pos hNR ε)).1 hfinal
  exact_mod_cast hcross

theorem ca_witness_exceptional {ε : ℝ} {q a N : ℕ} (hε : 0 < ε)
    (hN : IsCAMaximizer ε N) (hq : q.Prime) (ha : 1 ≤ a)
    (hval : valuation N q = a-1) : N ∈ exceptional (q ^ a) := by
  refine ⟨ca_maximizer_superabundant hε hN, fun hdiv => ?_⟩
  have hh := (hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt hN.1)).1 hdiv
  change a ≤ valuation N q at hh
  omega

theorem ca_witness_lower_bound {ε : ℝ} {q a N : ℕ} (hε : 0 < ε)
    (hN : IsCAMaximizer ε N) (hq : q.Prime) (ha : 1 ≤ a)
    (hval : valuation N q = a-1) (hf : (exceptional (q ^ a)).Finite) : N ≤ M (q ^ a) := by
  have hmem := ca_witness_exceptional hε hN hq ha hval
  exact le_csSup hf.bddAbove hmem

/-- The q,a-specific conclusion, conditional on the actual prescribed witness.
The construction/existence of that witness is deliberately not assumed globally.
-/
theorem prescribed_ca_witness_lower {q a N : ℕ} (hq : q.Prime) (ha : 1 ≤ a)
    (hN : IsCAMaximizer (caThreshold q a) N) (hval : valuation N q = a-1)
    (hf : (exceptional (q ^ a)).Finite) : N ≤ M (q ^ a) :=
  ca_witness_lower_bound (caThreshold_pos hq ha) hN hq ha hval hf

theorem prime_product_dvd_of_exponents {n : ℕ} (P : Finset ℕ) (c : ℕ → ℕ)
    (hc : ∀ r ∈ P, c r ≤ valuation n r) : (∏ r ∈ P, r ^ c r) ∣ n := by
  classical
  let f : ℕ →₀ ℕ := Finsupp.onFinset P (fun r => if r ∈ P then c r else 0)
    (by intro r hr; by_contra hn; simp [hn] at hr)
  have hf : f ≤ n.factorization := by
    intro r
    by_cases hr : r ∈ P
    · simpa [f, hr] using hc r hr
    · simp [f, hr]
  have hh := Nat.prod_pow_dvd_of_le_factorization hf
  have heq : f.prod (fun r k => r ^ k) = ∏ r ∈ P, r ^ c r := by
    dsimp only [f]
    rw [Finsupp.prod_onFinset _ _ _ _ (by intros; simp)]
    apply Finset.prod_congr rfl
    intro r hr
    simp [hr]
  rwa [heq] at hh

def lcmUpTo (p : ℕ) : ℕ := (Finset.Icc 1 p).lcm id

theorem PrimeStructure.small_integer_dvd {n p k : ℕ} (h : PrimeStructure n p)
    (hk : 0 < k) (hkp : k ≤ p) : k ∣ n := by
  apply (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hk) (Nat.ne_of_gt h.positive)).1
  intro r
  by_cases hr : r ∈ k.primeFactors
  · have hrprime := Nat.prime_of_mem_primeFactors hr
    have hrk := Nat.dvd_of_mem_primeFactors hr
    have hrle : r ≤ p := (Nat.le_of_dvd hk hrk).trans hkp
    have hrn := h.no_gap hrprime hrle
    have hpowdvd : r ^ valuation k r ∣ k :=
      (hrprime.pow_dvd_iff_le_factorization (Nat.ne_of_gt hk)).2 le_rfl
    have hpow : r ^ valuation k r ≤ p := (Nat.le_of_dvd hk hpowdvd).trans hkp
    exact (Nat.le_log_of_pow_le hrprime.one_lt hpow).trans
      (h.lowerExponent r hrprime hrn)
  · have hz : k.factorization r = 0 := Finsupp.notMem_support_iff.mp hr
    simp [hz]

theorem PrimeStructure.lcmUpTo_dvd {n p : ℕ} (h : PrimeStructure n p) : lcmUpTo p ∣ n := by
  apply Finset.lcm_dvd
  intro k hk
  have hh := Finset.mem_Icc.mp hk
  exact h.small_integer_dvd (k := k) (lt_of_lt_of_le Nat.zero_lt_one hh.1) hh.2

theorem PrimeStructure.lcmUpTo_le {n p : ℕ} (h : PrimeStructure n p) : lcmUpTo p ≤ n :=
  Nat.le_of_dvd h.positive h.lcmUpTo_dvd

def elementaryLower (q a : ℕ) : ℕ :=
  q ^ (a-1) * ∏ r ∈ primesBelow q, r ^ max (a-1) (Nat.log r q)

theorem elementaryLower_dvd_witness {N p q a : ℕ} (h : PrimeStructure N p)
    (hq : q.Prime) (ha : 2 ≤ a) (hval : valuation N q = a-1) : elementaryLower q a ∣ N := by
  have hqn : q ∣ N := (hq.dvd_iff_one_le_factorization (Nat.ne_of_gt h.positive)).2
    (by change 1 ≤ valuation N q; omega)
  have hqp := h.largest q hq hqn
  let P := insert q (primesBelow q)
  let c : ℕ → ℕ := fun r => if r = q then a-1 else max (a-1) (Nat.log r q)
  have hprod : (∏ r ∈ P, r ^ c r) ∣ N := by
    apply prime_product_dvd_of_exponents
    intro r hr
    by_cases heq : r = q
    · simpa [c, heq] using hval.ge
    · have hr' : r ∈ primesBelow q := (Finset.mem_insert.mp hr).resolve_left heq
      have hrr := (mem_primesBelow.1 hr').2
      have hrq := (mem_primesBelow.1 hr').1
      have hrn := h.no_gap hrr (hrq.le.trans hqp)
      have horder := h.ordered r q hrr hq hrq hqn
      have hlow := h.lowerExponent r hrr hrn
      have hlog : Nat.log r q ≤ Nat.log r p := Nat.log_mono_right hqp
      simp only [c, ite_eq_right heq]
      exact max_le (by omega) (hlog.trans hlow)
  have hqnot : q ∉ primesBelow q := by simp [mem_primesBelow]
  have heq : (∏ r ∈ P, r ^ c r) = elementaryLower q a := by
    dsimp only [P]
    rw [Finset.prod_insert hqnot]
    simp only [c, ite_eq_left rfl, elementaryLower]
    congr 1
    apply Finset.prod_congr rfl
    intro r hr
    have hne : r ≠ q := by have := (mem_primesBelow.1 hr).1; omega
    simp [hne]
  rwa [heq] at hprod

theorem elementaryLower_le_witness {N p q a : ℕ} (h : PrimeStructure N p)
    (hq : q.Prime) (ha : 2 ≤ a) (hval : valuation N q = a-1) : elementaryLower q a ≤ N :=
  Nat.le_of_dvd h.positive (elementaryLower_dvd_witness h hq ha hval)

end SuperabundantBounds
