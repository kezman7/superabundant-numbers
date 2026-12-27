module
public import SuperabundantBounds.RecordData
@[expose] public section
namespace SuperabundantBounds
open Finset
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def primes81 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79]
def bound81 : ℕ := 14980875251196792767049442300247625456000

def Candidate81 (n : ℕ) : Prop := ¬81∣n ∧ (n=1 ∨
  ((n=4 ∨ n=36 ∨ n.factorization n.maxPrimeFac=1) ∧
   (∀ r ∈ n.primeFactors, Nat.log r n.maxPrimeFac≤n.factorization r) ∧
   (∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors, q<r →
     Nat.log r (q^n.factorization q)≤n.factorization r+1 ∧ n.factorization r≤Nat.log r (q^n.factorization q)+1) ∧
   (∀ r ∈ n.primeFactors, r^n.factorization r<2^(n.factorization 2+2))))
instance (n : ℕ) : Decidable (Candidate81 n) := inferInstanceAs (Decidable (¬81∣n ∧ (n=1 ∨
  ((n=4 ∨ n=36 ∨ n.factorization n.maxPrimeFac=1) ∧
   (∀ r ∈ n.primeFactors, Nat.log r n.maxPrimeFac≤n.factorization r) ∧
   (∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors, q<r →
     Nat.log r (q^n.factorization q)≤n.factorization r+1 ∧ n.factorization r≤Nat.log r (q^n.factorization q)+1) ∧
   (∀ r ∈ n.primeFactors, r^n.factorization r<2^(n.factorization 2+2))))))

theorem exceptional81_candidate {n : ℕ} (hn : n∈exceptional 81) : Candidate81 n := by
  refine ⟨hn.2, ?_⟩
  by_cases hn1 : n=1
  · exact Or.inl hn1
  · right
    obtain ⟨p, hs⟩ := hasClassicalStructure n hn.1 hn1
    have hn2 : 1<n := by have := hn.1.pos; omega
    have hpEq : p=n.maxPrimeFac := le_antisymm (Nat.le_maxPrimeFac (Nat.ne_of_gt hn.1.pos) hs.prime hs.divides) (hs.largest _ (Nat.prime_maxPrimeFac_of_one_lt hn2) Nat.maxPrimeFac_dvd)
    subst p
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases h4 : n=4
      · exact Or.inl h4
      · by_cases h36 : n=36
        · exact Or.inr (Or.inl h36)
        · exact Or.inr (Or.inr (hs.terminal h4 h36))
    · exact fun r hr => hs.lowerExponent r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
    · intro q hq r hr hqr
      exact ⟨hs.distanceUpper q r (Nat.prime_of_mem_primeFactors hq) (Nat.prime_of_mem_primeFactors hr) hqr (Nat.dvd_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hr),
        hs.distanceLower q r (Nat.prime_of_mem_primeFactors hq) (Nat.prime_of_mem_primeFactors hr) hqr (Nat.dvd_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hr)⟩
    · exact fun r hr => hs.twoBound r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)

theorem exceptional81_cap {n : ℕ} (hn : n∈exceptional 81) : n.factorization 2≤7 := by
  by_cases hn1 : n=1
  · simp [hn1]
  obtain ⟨p, hs⟩ := hasClassicalStructure n hn.1 hn1
  by_cases h3n : 3∣n
  · have hh := E_bound hs Nat.prime_three (by decide : 2≤4) h3n (by simpa using hn.2)
    have he : E 3 4=7 := by decide +kernel
    simpa [he] using hh
  · have hh := missing_prime_le_W hs Nat.prime_three h3n
    have hw : W 3=4 := by decide +kernel
    rw [hw] at hh
    have hp2 : 2^n.factorization 2∣n := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn.1.pos)).2 le_rfl
    have hl := Nat.le_log_of_pow_le (by decide : 1<2) ((Nat.le_of_dvd hn.1.pos hp2).trans hh)
    have he : Nat.log 2 4=2 := by decide +kernel
    rw [he] at hl
    omega

theorem exceptional81_support {n : ℕ} (hn : n∈exceptional 81) : n.primeFactors⊆primes81.toFinset := by
  have he : primes81.toFinset=primesBelow 81 := by decide +kernel
  rw [he]
  intro r hr
  apply mem_primesBelow.mpr
  have hprime := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hcut := hn.1.primePower_cutoff hprime Nat.prime_three hrd
  have hk3 : n.factorization 3<4 := by
    by_contra h
    have hd : 3^4∣n := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn.1.pos)).2 (by omega)
    exact hn.2 (by simpa using hd)
  have hle : 3^(n.factorization 3+1)≤81 := Nat.pow_le_pow_right (by decide : 0<3) (show n.factorization 3+1≤4 by omega)
  exact ⟨hcut.trans_le hle,hprime⟩

theorem exceptional81_enumerated {n : ℕ} (hn : n∈exceptional 81) : (n,sigma n)∈canonicalPairs primes81 7 bound81 := by
  have hp : ∀ p ∈ primes81, p.Prime := by decide +kernel
  have hsort : primes81.Pairwise (· < ·) := by decide +kernel
  have hnd : primes81.Nodup := by decide +kernel
  have hc : ∀ p ∈ primes81, n.factorization p≤7 := by
    intro p hpm
    have hprime := hp p hpm
    rcases eq_or_lt_of_le hprime.two_le with heq|hgt
    · simpa [←heq] using exceptional81_cap hn
    · exact (hn.1.ordered_all Nat.prime_two hprime hgt).trans (exceptional81_cap hn)
  have hT : n≤bound81 := by
    have hh := exceptional_primePower_refined hasClassicalStructure (q := 3) (a := 4) Nat.prime_three (by decide) (by simpa using hn)
    have he : Uhat 3 4=bound81 := by decide +kernel
    simpa [he] using hh
  have hrep := factors_reconstruct hnd (Nat.ne_of_gt hn.1.pos) (exceptional81_support hn)
  have hh := canonicalPairs_cover (fun p hpm => (hp p hpm).pos) n.factorization (superabundant_orderedExponents hn.1 hp hsort hc) (by simpa [hrep.1] using hT)
  simpa [hrep.1,hrep.2] using hh


/-- A bounded divisibility search avoids expensive factor-list evaluation in certificates. -/
def boundedVal (p n : ℕ) : ℕ := Nat.findGreatest (fun k => p^k∣n) 7

theorem boundedVal_eq {p n : ℕ} (hp : p.Prime) (hn : n≠0) (hk : n.factorization p≤7) :
    boundedVal p n=n.factorization p := by
  unfold boundedVal
  apply le_antisymm
  · apply (hp.pow_dvd_iff_le_factorization hn).1
    exact Nat.findGreatest_spec (P := fun k => p^k∣n) (m := 0) (by decide : 0≤7) (by simp)
  · exact Nat.le_findGreatest hk ((hp.pow_dvd_iff_le_factorization hn).2 le_rfl)

def finiteLargest (n : ℕ) : ℕ := primes81.toFinset.sup (fun r => if r∣n then r else 0)

def CandidateFast81 (n : ℕ) : Prop := ¬81∣n ∧ (n=1 ∨
  ((n=4 ∨ n=36 ∨ boundedVal (finiteLargest n) n=1) ∧
   (∀ r ∈ primes81.toFinset, r∣n → Nat.log r (finiteLargest n)≤boundedVal r n) ∧
   (∀ q ∈ primes81.toFinset, ∀ r ∈ primes81.toFinset, q<r → q∣n → r∣n →
     Nat.log r (q^boundedVal q n)≤boundedVal r n+1 ∧ boundedVal r n≤Nat.log r (q^boundedVal q n)+1) ∧
   (∀ r ∈ primes81.toFinset, r∣n → r^boundedVal r n<2^(boundedVal 2 n+2))))

instance (n : ℕ) : Decidable (CandidateFast81 n) := by
  unfold CandidateFast81
  infer_instance

theorem exceptional81_candidate_fast {n : ℕ} (hn : n∈exceptional 81) : CandidateFast81 n := by
  refine ⟨hn.2,?_⟩
  by_cases hn1 : n=1
  · exact Or.inl hn1
  · right
    obtain ⟨p,hs⟩ := hasClassicalStructure n hn.1 hn1
    have hpall : ∀ r ∈ primes81.toFinset, r.Prime := by decide +kernel
    have hv : ∀ r, r.Prime → boundedVal r n=n.factorization r := by
      intro r hr
      apply boundedVal_eq hr (Nat.ne_of_gt hn.1.pos)
      rcases eq_or_lt_of_le hr.two_le with heq|hlt
      · simpa [←heq] using exceptional81_cap hn
      · exact (hn.1.ordered_all Nat.prime_two hr hlt).trans (exceptional81_cap hn)
    have hpmem : p∈primes81.toFinset := exceptional81_support hn
      (Nat.mem_primeFactors.mpr ⟨hs.prime,hs.divides,Nat.ne_of_gt hn.1.pos⟩)
    have hlarge : finiteLargest n=p := by
      apply le_antisymm
      · apply Finset.sup_le
        intro r hr
        by_cases hrd : r∣n
        · simpa [hrd] using hs.largest r (hpall r hr) hrd
        · simp [hrd]
      · have hh : (if p∣n then p else 0)≤finiteLargest n := Finset.le_sup (f := fun r => if r∣n then r else 0) hpmem
        simpa [hs.divides] using hh
    rw [hlarge]
    refine ⟨?_,?_,?_,?_⟩
    · by_cases h4 : n=4
      · exact Or.inl h4
      · by_cases h36 : n=36
        · exact Or.inr (Or.inl h36)
        · exact Or.inr (Or.inr (by rw [hv p hs.prime]; exact hs.terminal h4 h36))
    · intro r hr hrd
      rw [hv r (hpall r hr)]
      exact hs.lowerExponent r (hpall r hr) hrd
    · intro q hq r hr hqr hqd hrd
      rw [hv q (hpall q hq),hv r (hpall r hr)]
      exact ⟨hs.distanceUpper q r (hpall q hq) (hpall r hr) hqr hqd hrd,
        hs.distanceLower q r (hpall q hq) (hpall r hr) hqr hqd hrd⟩
    · intro r hr hrd
      rw [hv r (hpall r hr),hv 2 Nat.prime_two]
      exact hs.twoBound r (hpall r hr) hrd

def exceptionPredicate (x : ℕ × ℕ) : Bool := if CandidateFast81 x.1 then decide (x.1∈exceptions81List ∨
    (0<(witnessTree360.lookup (x.1-1) (1,1)).1 ∧ (witnessTree360.lookup (x.1-1) (1,1)).1<x.1 ∧
    x.2*(witnessTree360.lookup (x.1-1) (1,1)).1≤(witnessTree360.lookup (x.1-1) (1,1)).2*x.1)) else true
end SuperabundantBounds
