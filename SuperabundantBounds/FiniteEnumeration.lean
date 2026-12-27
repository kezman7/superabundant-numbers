module
public import SuperabundantBounds.ClassicalProofs
public import SuperabundantBounds.Certificates
@[expose] public section
namespace SuperabundantBounds
open Finset
set_option maxHeartbeats 0

def fastSigma (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, ∑ j ∈ range (n.factorization p+1), p^j
theorem fastSigma_eq_sigma {n : ℕ} (hn : n≠0) : fastSigma n=sigma n := by
  symm
  exact ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn |>.trans (by simp [fastSigma])
def factorN (ps : List ℕ) (f : ℕ → ℕ) : ℕ := (ps.map (fun p => p^f p)).prod
def factorS (ps : List ℕ) (f : ℕ → ℕ) : ℕ := (ps.map (fun p => ∑ j ∈ range (f p+1), p^j)).prod
def OrderedExponents : List ℕ → (ℕ → ℕ) → ℕ → Prop
  | [], _, _ => True
  | p::ps, f, cap => f p≤cap ∧ OrderedExponents ps f (f p)

theorem orderedExponents_bound {ps : List ℕ} {f : ℕ → ℕ} {cap : ℕ} (h : OrderedExponents ps f cap) : ∀ p ∈ ps, f p≤cap := by
  induction ps generalizing cap with
  | nil => simp
  | cons p ps ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact h.1
    · exact (ih h.2 r hr).trans h.1

theorem factorN_pos {ps : List ℕ} (hp : ∀ p ∈ ps, 0<p) (f : ℕ → ℕ) : 0<factorN ps f := by
  unfold factorN
  apply List.prod_pos
  intro x hx
  obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hx
  exact pow_pos (hp p hp') _

theorem factors_zero {ps : List ℕ} {f : ℕ → ℕ} (h : OrderedExponents ps f 0) : factorN ps f=1 ∧ factorS ps f=1 := by
  have hz : ∀ p ∈ ps, f p=0 := by intro p hp; have := orderedExponents_bound h p hp; omega
  constructor
  · unfold factorN
    apply List.prod_eq_one
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    simp [hz p hp]
  · unfold factorS
    apply List.prod_eq_one
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    simp [hz p hp]

def canonicalPairs : List ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | [], _, _ => [(1,1)]
  | p::ps, cap, T => (1,1)::((List.range cap).flatMap fun i =>
      let e := i+1
      let pe := p^e
      if pe≤T then (canonicalPairs ps e (T/pe)).map (fun x => (pe*x.1, (∑ j ∈ range (e+1), p^j)*x.2)) else [])

theorem canonicalPairs_cover {ps : List ℕ} (hp : ∀ p ∈ ps, 0<p) (f : ℕ → ℕ) {cap T : ℕ} (hord : OrderedExponents ps f cap) (hT : factorN ps f≤T) : (factorN ps f, factorS ps f)∈canonicalPairs ps cap T := by
  induction ps generalizing cap T with
  | nil => simp [factorN, factorS, canonicalPairs]
  | cons p ps ih =>
    by_cases he : f p=0
    · have hz := factors_zero (by simpa [he] using hord.2 : OrderedExponents ps f 0)
      have hN : factorN (p::ps) f=1 := by
        simp only [factorN, List.map_cons, List.prod_cons, he, pow_zero, one_mul]
        exact hz.1
      have hS : factorS (p::ps) f=1 := by
        simp only [factorS, List.map_cons, List.prod_cons, he, Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul]
        exact hz.2
      rw [hN, hS]
      exact List.mem_cons_self
    · have hepos : 0<f p := Nat.pos_of_ne_zero he
      have hpe : 0<p^f p := pow_pos (hp p (by simp)) _
      have htail := factorN_pos (ps := ps) (fun r hr => hp r (by simp [hr])) f
      have hT' : p^f p*factorN ps f≤T := by simpa [factorN] using hT
      have hpeT : p^f p≤T := (Nat.le_mul_of_pos_right _ htail).trans hT'
      have htailT : factorN ps f≤T/(p^f p) := (Nat.le_div_iff_mul_le hpe).2 (by simpa [mul_comm] using hT')
      have hmem := ih (fun r hr => hp r (by simp [hr])) hord.2 htailT
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨f p-1, List.mem_range.mpr (by have := hord.1; omega), ?_⟩
      simp only [show f p-1+1=f p by omega, ite_eq_left hpeT]
      apply List.mem_map.mpr
      exact ⟨(factorN ps f, factorS ps f), hmem, by simp [factorN, factorS]⟩

theorem factors_reconstruct {ps : List ℕ} (hnd : ps.Nodup) {n : ℕ} (hn : n≠0) (hcover : n.primeFactors⊆ps.toFinset) : factorN ps n.factorization=n ∧ factorS ps n.factorization=sigma n := by
  constructor
  · unfold factorN
    rw [←List.prod_toFinset _ hnd]
    calc
      (∏ p ∈ ps.toFinset, p^n.factorization p)=∏ p ∈ n.primeFactors, p^n.factorization p := by
        apply (Finset.prod_subset hcover ?_).symm
        intro p _ hnot
        have hz : n.factorization p=0 := Finsupp.notMem_support_iff.mp hnot
        simp [hz]
      _=n := Nat.prod_factorization_pow_eq_self hn
  · unfold factorS
    rw [←List.prod_toFinset _ hnd, ←fastSigma_eq_sigma hn]
    apply (Finset.prod_subset hcover ?_).symm
    intro p _ hnot
    have hz : n.factorization p=0 := Finsupp.notMem_support_iff.mp hnot
    simp [hz]

theorem Superabundant.ordered_all {n q r : ℕ} (hn : Superabundant n) (hq : q.Prime) (hr : r.Prime) (hqr : q<r) : n.factorization r≤n.factorization q := by
  by_cases hrn : r∣n
  · exact hn.ordered hq hr hqr hrn
  · simp [Nat.factorization_eq_zero_of_not_dvd hrn]

theorem superabundant_orderedExponents {n : ℕ} (hn : Superabundant n) {ps : List ℕ} (hp : ∀ p ∈ ps, p.Prime) (hs : ps.Pairwise (· < ·)) {cap : ℕ} (hc : ∀ p ∈ ps, n.factorization p≤cap) : OrderedExponents ps n.factorization cap := by
  induction ps generalizing cap with
  | nil => trivial
  | cons p ps ih =>
    refine ⟨hc p (by simp), ih (fun r hr => hp r (by simp [hr])) (List.pairwise_cons.mp hs).2 ?_⟩
    intro r hr
    exact hn.ordered_all (hp p (by simp)) (hp r (by simp [hr])) ((List.pairwise_cons.mp hs).1 r hr)

theorem superabundant_mem_canonicalPairs {n T : ℕ} (hn : Superabundant n) (hT : n≤T) (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) (hs : ps.Pairwise (· < ·)) (hnd : ps.Nodup) (hcover : n.primeFactors⊆ps.toFinset) : (n,sigma n)∈canonicalPairs ps (Nat.log 2 T) T := by
  have hc : ∀ p ∈ ps, n.factorization p≤Nat.log 2 T := by
    intro p hpm
    have hprime := hp p hpm
    have hd : p^n.factorization p∣n := (hprime.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn.pos)).2 le_rfl
    apply Nat.le_log_of_pow_le (by decide)
    exact (Nat.pow_le_pow_left hprime.two_le _).trans ((Nat.le_of_dvd hn.pos hd).trans hT)
  have hrep := factors_reconstruct hnd (Nat.ne_of_gt hn.pos) hcover
  have hh := canonicalPairs_cover (fun p hpm => (hp p hpm).pos) n.factorization (superabundant_orderedExponents hn hp hs hc) (by simpa [hrep.1] using hT)
  simpa [hrep.1,hrep.2] using hh

def checkCanonical (pred : ℕ × ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, an, asig => pred (an,asig)
  | p::ps, cap, T, an, asig => pred (an,asig) && ((List.range cap).all fun i =>
      let e := i+1
      let pe := p^e
      if pe≤T then checkCanonical pred ps e (T/pe) (an*pe) (asig*(∑ j ∈ range (e+1), p^j)) else true)

theorem checkCanonical_sound (pred : ℕ × ℕ → Bool) (ps : List ℕ) (cap T an asig : ℕ) (h : checkCanonical pred ps cap T an asig=true) : ∀ x ∈ canonicalPairs ps cap T, pred (an*x.1,asig*x.2)=true := by
  induction ps generalizing cap T an asig with
  | nil => simpa [checkCanonical, canonicalPairs] using h
  | cons p ps ih =>
    simp only [checkCanonical, Bool.and_eq_true, List.all_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with hx|hx
    · subst x; simpa using h.1
    · obtain ⟨i, hi, hix⟩ := List.mem_flatMap.mp hx
      have hc := h.2 i hi
      by_cases hpe : p^(i+1)≤T
      · simp only [ite_eq_left hpe] at hix hc
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hix
        have hh := ih (i+1) (T/p^(i+1)) (an*p^(i+1)) (asig*∑ j ∈ range (i+1+1), p^j) hc y hy
        simpa only [mul_assoc] using hh
      · simp [hpe] at hix
/-- A pruning guard is sound when the predicate is true on every multiple of d. -/
def checkSkipping (pred : ℕ × ℕ → Bool) (d : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, an, asig => if d∣an then true else pred (an,asig)
  | p::ps, cap, T, an, asig => if d∣an then true else
    pred (an,asig) && ((List.range cap).all fun i =>
      let e := i+1
      let pe := p^e
      if pe≤T then checkSkipping pred d ps e (T/pe) (an*pe) (asig*(∑ j ∈ range (e+1), p^j)) else true)

theorem checkSkipping_sound (pred : ℕ × ℕ → Bool) (d : ℕ)
    (hskip : ∀ an asig, d∣an → ∀ u v, pred (an*u,asig*v)=true)
    (ps : List ℕ) (cap T an asig : ℕ)
    (h : checkSkipping pred d ps cap T an asig=true) :
    ∀ x ∈ canonicalPairs ps cap T, pred (an*x.1,asig*x.2)=true := by
  induction ps generalizing cap T an asig with
  | nil =>
    by_cases hd : d∣an
    · intro x _; exact hskip an asig hd x.1 x.2
    · simpa [checkSkipping, hd, canonicalPairs] using h
  | cons p ps ih =>
    by_cases hd : d∣an
    · intro x _; exact hskip an asig hd x.1 x.2
    · simp only [checkSkipping, ite_eq_right hd, Bool.and_eq_true, List.all_eq_true] at h
      intro x hx
      rcases List.mem_cons.mp hx with hx|hx
      · subst x; simpa using h.1
      · obtain ⟨i,hi,hix⟩ := List.mem_flatMap.mp hx
        have hc := h.2 i hi
        by_cases hpe : p^(i+1)≤T
        · simp only [ite_eq_left hpe] at hix hc
          obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hix
          have hh := ih (i+1) (T/p^(i+1)) (an*p^(i+1)) (asig*∑ j ∈ range (i+1+1), p^j) hc y hy
          simpa only [mul_assoc] using hh
        · simp [hpe] at hix
/-- Compose checked child blocks without reevaluating an entire closed tree. -/
theorem checkSkipping_step (pred : ℕ × ℕ → Bool) (d p : ℕ) (ps : List ℕ)
    (cap T an asig : ℕ) (hskip : ¬d∣an) (hhead : pred (an,asig)=true)
    (hchildren : ∀ i ∈ List.range cap, p^(i+1)≤T →
      checkSkipping pred d ps (i+1) (T/p^(i+1)) (an*p^(i+1))
        (asig*∑ j ∈ Finset.range (i+1+1), p^j)=true) :
    checkSkipping pred d (p::ps) cap T an asig=true := by
  rw [checkSkipping,ite_eq_right hskip,Bool.and_eq_true]
  refine ⟨hhead,List.all_eq_true.mpr ?_⟩
  intro i hi
  by_cases hpe : p^(i+1)≤T
  · rw [ite_eq_left hpe]
    exact hchildren i hi hpe
  · rw [ite_eq_right hpe]
end SuperabundantBounds
