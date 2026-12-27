module
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.Divisors
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Set.Card
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases

/-!
# Definitions and exact exceptional-set identities

The definition of superabundance uses natural-number cross products.
`superabundant_iff_rat` proves its equivalence to the usual quotient definition.
No structural theorem about superabundant prime exponents is assumed here.
-/

@[expose] public section
namespace SuperabundantBounds

def sigma (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n

def abundancy (n : ℕ) : ℚ := (sigma n : ℚ) / (n : ℚ)

def Superabundant (n : ℕ) : Prop :=
  0 < n ∧ ∀ m ∈ Finset.range n, 0 < m → sigma m * n < sigma n * m

instance (n : ℕ) : Decidable (Superabundant n) :=
  inferInstanceAs (Decidable (0 < n ∧
    ∀ m ∈ Finset.range n, 0 < m → sigma m * n < sigma n * m))

def exceptional (d : ℕ) : Set ℕ := {n | Superabundant n ∧ ¬d ∣ n}

instance (d n : ℕ) : Decidable (n ∈ exceptional d) :=
  inferInstanceAs (Decidable (Superabundant n ∧ ¬d ∣ n))

def IsLastException (d N : ℕ) : Prop :=
  N ∈ exceptional d ∧ ∀ n ∈ exceptional d, n ≤ N

noncomputable def M (d : ℕ) : ℕ := sSup (exceptional d)

theorem Superabundant.pos {n : ℕ} (h : Superabundant n) : 0 < n := h.1

theorem Superabundant.record {m n : ℕ} (h : Superabundant n)
    (hm : 0 < m) (hmn : m < n) : sigma m * n < sigma n * m :=
  h.2 m (Finset.mem_range.mpr hmn) hm

theorem sigma_pos {n : ℕ} (hn : 0 < n) : 0 < sigma n :=
  ArithmeticFunction.sigma_pos 1 n (Nat.ne_of_gt hn)

theorem abundancy_pos {n : ℕ} (hn : 0 < n) : 0 < abundancy n := by
  exact div_pos (by exact_mod_cast sigma_pos hn) (by exact_mod_cast hn)

theorem superabundant_iff_rat (n : ℕ) : Superabundant n ↔
    0 < n ∧ ∀ m, 0 < m → m < n → abundancy m < abundancy n := by
  constructor
  · intro h
    refine ⟨h.pos, fun m hm hmn => ?_⟩
    apply (div_lt_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast h.pos)).2
    exact_mod_cast h.record hm hmn
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun m hm hmpos => ?_⟩
    have hh := (div_lt_div_iff₀ (by exact_mod_cast hmpos : (0 : ℚ) < m)
      (by exact_mod_cast hn : (0 : ℚ) < n)).1 (h m hmpos (Finset.mem_range.mp hm))
    exact_mod_cast hh

theorem one_superabundant : Superabundant 1 := by decide

theorem one_mem_exceptional {d : ℕ} (hd : 2 ≤ d) : 1 ∈ exceptional d := by
  refine ⟨one_superabundant, ?_⟩
  intro h
  have := Nat.le_of_dvd (by decide : 0 < 1) h
  omega

theorem exceptional_one : exceptional 1 = ∅ := by
  ext n
  simp [exceptional]

theorem not_superabundant_of_witness {m n : ℕ} (hm : 0 < m) (hmn : m < n)
    (hw : sigma n * m ≤ sigma m * n) : ¬Superabundant n := by
  intro h
  exact (Nat.not_le_of_lt (h.record hm hmn)) hw

theorem exceptional_mono {d e : ℕ} (hde : d ∣ e) : exceptional d ⊆ exceptional e := by
  rintro n ⟨hn, hdn⟩
  exact ⟨hn, fun hen => hdn (dvd_trans hde hen)⟩

theorem exceptional_lcm (d e : ℕ) :
    exceptional (Nat.lcm d e) = exceptional d ∪ exceptional e := by
  ext n
  simp only [exceptional, Set.mem_ofPred_eq, Set.mem_union, Nat.lcm_dvd_iff]
  tauto

theorem dvd_iff_primePower_dvd {d n : ℕ} (hd : d ≠ 0) (hn : n ≠ 0) :
    d ∣ n ↔ ∀ q ∈ d.primeFactors, q ^ d.factorization q ∣ n := by
  constructor
  · intro h q hq
    exact ((Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization hn).2
      (((Nat.factorization_le_iff_dvd hd hn).2 h) q)
  · intro h
    apply (Nat.factorization_le_iff_dvd hd hn).1
    intro q
    by_cases hq : q ∈ d.primeFactors
    · exact ((Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization hn).1
        (h q hq)
    · have hz : d.factorization q = 0 := Finsupp.notMem_support_iff.mp hq
      simp [hz]

theorem exceptional_primePower_iff {d n : ℕ} (hd : d ≠ 0) :
    n ∈ exceptional d ↔
      ∃ q ∈ d.primeFactors, n ∈ exceptional (q ^ d.factorization q) := by
  classical
  constructor
  · rintro ⟨hn, hdn⟩
    have hh : ¬∀ q ∈ d.primeFactors, q ^ d.factorization q ∣ n := by
      intro hh
      exact hdn ((dvd_iff_primePower_dvd hd (Nat.ne_of_gt hn.pos)).2 hh)
    push Not at hh
    obtain ⟨q, hq, hqn⟩ := hh
    exact ⟨q, hq, hn, hqn⟩
  · rintro ⟨q, hq, hn, hqn⟩
    refine ⟨hn, fun hdn => hqn ?_⟩
    exact (dvd_iff_primePower_dvd hd (Nat.ne_of_gt hn.pos)).1 hdn q hq

theorem exceptional_eq_primePower_union {d : ℕ} (hd : d ≠ 0) :
    exceptional d = ⋃ q ∈ (d.primeFactors : Set ℕ),
      exceptional (q ^ d.factorization q) := by
  ext n
  simpa only [Set.mem_iUnion, Finset.mem_coe, exists_prop] using
    (exceptional_primePower_iff (n := n) hd)

theorem finite_exceptional_of_bound {d B : ℕ}
    (hB : ∀ n ∈ exceptional d, n ≤ B) : (exceptional d).Finite := by
  exact (Set.finite_Iic B).subset hB

theorem M_isGreatest {d : ℕ} (hd : 2 ≤ d) (hf : (exceptional d).Finite) :
    IsGreatest (exceptional d) (M d) := by
  exact (Set.Nonempty.isGreatest_csSup ⟨1, one_mem_exceptional hd⟩ hf)

theorem M_eq_of_last {d N : ℕ} (h : IsLastException d N) : M d = N := by
  exact le_antisymm
    (csSup_le ⟨N, h.1⟩ h.2)
    (le_csSup ⟨N, h.2⟩ h.1)

theorem primePower_bound_implies_general {d : ℕ} (hd : d ≠ 0) (B : ℕ → ℕ)
    (hB : ∀ q ∈ d.primeFactors,
      ∀ n ∈ exceptional (q ^ d.factorization q), n ≤ B q) :
    ∀ n ∈ exceptional d, n ≤ d.primeFactors.sup B := by
  intro n hn
  obtain ⟨q, hq, hnq⟩ := (exceptional_primePower_iff hd).1 hn
  exact (hB q hq n hnq).trans (Finset.le_sup hq)

theorem max_primePower_reduction {d : ℕ} (hd : 2 ≤ d)
    (hf : (exceptional d).Finite)
    (hpow : ∀ q ∈ d.primeFactors,
      IsGreatest (exceptional (q ^ d.factorization q)) (M (q ^ d.factorization q))) :
    M d = d.primeFactors.sup (fun q => M (q ^ d.factorization q)) := by
  have hd0 : d ≠ 0 := by omega
  have hg := M_isGreatest hd hf
  apply le_antisymm
  · exact primePower_bound_implies_general hd0 _
      (fun q hq n hn => (hpow q hq).2 hn) _ hg.1
  · apply Finset.sup_le
    intro q hq
    apply hg.2
    exact (exceptional_primePower_iff hd0).2 ⟨q, hq, (hpow q hq).1⟩

/-- Every positive integer is dominated by a no-larger superabundant integer. -/
theorem exists_superabundant_dominator (n : ℕ) (hn : 0 < n) :
    ∃ s, Superabundant s ∧ s ≤ n ∧ abundancy n ≤ abundancy s := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsa : Superabundant n
    · exact ⟨n, hsa, le_rfl, le_rfl⟩
    · have hbad : ∃ m ∈ Finset.range n, 0 < m ∧ ¬sigma m * n < sigma n * m := by
        simpa only [Superabundant, hn, true_and, not_forall, not_imp, exists_prop] using hsa
      obtain ⟨m, hmrange, hm, hbad⟩ := hbad
      have hmn := Finset.mem_range.mp hmrange
      obtain ⟨s, hs, hsm, hdom⟩ := ih m hmn hm
      refine ⟨s, hs, hsm.trans hmn.le, ?_⟩
      apply le_trans ?_ hdom
      apply (div_le_div_iff₀ (by exact_mod_cast hn) (by exact_mod_cast hm)).2
      exact_mod_cast (Nat.le_of_not_gt hbad)

/-- Justifies extracting records from any finite list containing all SA integers up to T. -/
theorem records_correct_of_cover (C : Finset ℕ) (T n : ℕ) (hn : 0 < n) (hnT : n ≤ T)
    (hcover : ∀ s, Superabundant s → s ≤ T → s ∈ C) :
    Superabundant n ↔ ∀ m ∈ C, 0 < m → m < n → abundancy m < abundancy n := by
  constructor
  · intro h m _ hm hmn
    exact (superabundant_iff_rat n).1 h |>.2 m hm hmn
  · intro h
    apply (superabundant_iff_rat n).2
    refine ⟨hn, fun m hm hmn => ?_⟩
    obtain ⟨s, hs, hsm, hdom⟩ := exists_superabundant_dominator m hm
    exact hdom.trans_lt (h s (hcover s hs (hsm.trans (hmn.le.trans hnT)))
      hs.pos (hsm.trans_lt hmn))

end SuperabundantBounds
