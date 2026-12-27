module
public import SuperabundantBounds.RecordVerification
public import SuperabundantBounds.Examples

/-! Exact exceptions via an Euler product and a certified record prefix. -/
@[expose] public section
namespace SuperabundantBounds
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def support41 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41]

/-- A finite Euler bound, including absent primes with exponent zero. -/
theorem eulerList (ps : List ℕ) (hp : ∀ p ∈ ps, 1 ≤ p) (f : ℕ → ℕ) :
    factorS ps f * (ps.map (fun r => r-1)).prod ≤ factorN ps f * ps.prod := by
  induction ps with
  | nil => simp [factorS, factorN]
  | cons p ps ih =>
    have he : (∑ j ∈ range (f p + 1), p^j) * (p-1) ≤ p^(f p)*p := by
      rw [geom_sum_mul_of_one_le (hp p (by simp)), pow_succ]
      exact Nat.sub_le _ _
    simp only [factorS, factorN, List.map_cons, List.prod_cons]
    rw [mul_mul_mul_comm, mul_mul_mul_comm (p ^ f p)]
    exact Nat.mul_le_mul he (ih fun r hr => hp r (List.mem_cons_of_mem _ hr))

/-- The record at T beats the Euler product for all primes below 43. -/
theorem smallSupport_bound {n : ℕ} (hn : Superabundant n)
    (hc : n.primeFactors ⊆ support41.toFinset) : n ≤ recordLimit := by
  by_contra! h
  have hv := hn.record (by decide : 0 < recordLimit) h
  have ht : (recordLimit,4571424370534373130240000) ∈ records147 := by decide +kernel
  have hs : fastSigma recordLimit = 4571424370534373130240000 :=
    (records147_arithmetic _ ht).2
  rw [fastSigma_eq_sigma (by decide : recordLimit ≠ 0)] at hs
  rw [hs] at hv
  have he := eulerList support41 (by decide +kernel) n.factorization
  obtain ⟨h1,h2⟩ := factors_reconstruct (by decide +kernel : support41.Nodup)
    hn.pos.ne' hc
  rw [h1,h2] at he
  change sigma n * 44144787456000 ≤ n * 304250263527210 at he
  unfold recordLimit at hv
  omega

theorem recordPrefix_complete {n : ℕ} (hn : Superabundant n) (hT : n ≤ recordLimit) :
    n ∈ records147.map Prod.fst := by
  have hm := superabundant_mem_canonicalPairs hn hT recordPrimes recordPrimes_prime
    recordPrimes_sorted recordPrimes_nodup (records_support hn hT)
  have hd := checkCanonical_sound recordPredicate recordPrimes (Nat.log 2 recordLimit)
    recordLimit 1 1 records_canonical_checked (n,sigma n) hm
  simp only [one_mul, recordPredicate, decide_eq_true_eq] at hd
  let w := recordTree.lookup n (1,1)
  have hw : w ∈ records147 := by
    rcases recordTree.lookup_mem n (1,1) with h|h
    · rwa [recordTree_entries] at h
    · unfold w; rw [h]; exact records147_one
  change DominatesPair w (n,sigma n) at hd
  refine List.mem_map.mpr ⟨w, hw, ?_⟩
  apply le_antisymm hd.2.1
  by_contra! h
  have hh := hn.record hd.1 h
  have hs := (records147_arithmetic w hw).2
  rw [fastSigma_eq_sigma hd.1.ne'] at hs
  rw [hs] at hh
  exact (not_lt_of_ge hd.2.2) hh

def tableSet (d : ℕ) : Finset ℕ :=
  ((records147.map Prod.fst).filter (fun n => decide (¬d ∣ n))).toFinset

theorem tableSet_exact {d : ℕ} (hbound : ∀ n ∈ exceptional d, n ≤ recordLimit) :
    exceptional d = (tableSet d : Set ℕ) := by
  ext n
  simp only [tableSet, Finset.mem_coe, List.mem_toFinset,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · exact fun hn => ⟨recordPrefix_complete hn.1 (hbound n hn), hn.2⟩
  · rintro ⟨h,hnd⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact ⟨records147_superabundant x hx, hnd⟩

theorem smallPowerSupport {d n : ℕ} (hd : d ≠ 0)
    (hcap : ∀ q ∈ d.primeFactors, q^d.factorization q ≤ 43)
    (hn : n ∈ exceptional d) : n ≤ recordLimit := by
  apply smallSupport_bound hn.1
  intro r hr
  obtain ⟨q,hq,hm⟩ := (exceptional_primePower_iff hd).mp hn
  have hn1 : n ≠ 1 := by intro h; simp [h] at hr
  obtain ⟨p,hp⟩ := hasClassicalStructure n hn.1 hn1
  have hcut := hp.primePower_cutoff (Nat.prime_of_mem_primeFactors hq)
    ((Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hd
      (Nat.dvd_of_mem_primeFactors hq)) hm.2
  rw [show support41.toFinset = primesBelow 43 by decide +kernel]
  exact mem_primesBelow.mpr ⟨lt_of_le_of_lt
    (hp.largest r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr))
    (lt_of_lt_of_le hcut (hcap q hq)), Nat.prime_of_mem_primeFactors hr⟩

theorem tableResult {d m c : ℕ} (he : exceptional d = (tableSet d : Set ℕ))
    (hc : (tableSet d).card = c) (hm : m ∈ tableSet d)
    (hu : ∀ n ∈ tableSet d, n ≤ m) :
    M d = m ∧ (exceptional d).ncard = c := by
  constructor
  · apply M_eq_of_last
    rw [IsLastException,he]
    exact ⟨hm,hu⟩
  · rwa [he, Set.ncard_coe_finset]

theorem table23 : M 23 = 48886437600 ∧ (exceptional 23).ncard = 60 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table759 : M 759 = 48886437600 ∧ (exceptional 759).ncard = 60 := by
  rw [M759_eq_M23 hasClassicalStructure, exceptional759_eq23 hasClassicalStructure]
  exact table23


/-- For a fixed support and positive exponents, bound the ratio by branching
only on powers that fit after reserving the mandatory primorial. -/
def checkFull : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, a, b => decide (a ≤ b)
  | p::ps, cap, t, a, b =>
    (List.range cap).all fun i =>
      let v := p^(i+1)
      if v*ps.prod ≤ t then
        checkFull ps (i+1) (t/v) (a*(∑ j ∈ range (i+2), p^j)) (b*v)
      else true

theorem fullSound (ps : List ℕ) (f : ℕ → ℕ) (cap t a b : ℕ)
    (hp : ∀ p ∈ ps, 0 < p) (hf : ∀ p ∈ ps, 0 < f p)
    (ho : OrderedExponents ps f cap) (ht : factorN ps f ≤ t)
    (h : checkFull ps cap t a b) :
    a * factorS ps f ≤ b * factorN ps f := by
  induction ps generalizing cap t a b with
  | nil => simpa [checkFull, factorS, factorN] using h
  | cons p ps ih =>
    have hp' : ∀ r ∈ ps, 0 < r := fun r hr => hp r (by simp [hr])
    have hf' : ∀ r ∈ ps, 0 < f r := fun r hr => hf r (by simp [hr])
    have hprod : ps.prod ≤ factorN ps f := by
      clear ih h ht ho hp hf
      induction ps with
      | nil => simp [factorN]
      | cons r rs ih =>
        exact Nat.mul_le_mul (Nat.le_self_pow (by have := hf' r (by simp); omega) r)
          (ih (fun s hs => hp' s (by simp [hs])) (fun s hs => hf' s (by simp [hs])))
    change p^f p * factorN ps f ≤ t at ht
    have he : 0 < f p := hf p (by simp)
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [checkFull,List.all_eq_true] at h
    have hcap : f p ≤ cap := ho.1
    specialize h i (List.mem_range.mpr (by omega))
    simp only [show i+1=f p by omega, show i+2=f p+1 by omega, ite_eq_left ((Nat.mul_le_mul_left _ hprod).trans ht)] at h
    have hv : 0 < p^f p := pow_pos (hp p (by simp)) _
    have hsub := ih _ _ _ _ hp' hf' ho.2
      ((Nat.le_div_iff_mul_le hv).mpr ((Nat.mul_comm _ _).le.trans ht : factorN ps f * p^f p ≤ t)) h
    simpa only [factorS, factorN, List.map_cons, List.prod_cons, mul_assoc] using hsub

def support43 : List ℕ := support41 ++ [43]
def nextLimit : ℕ := 9854961523502269526352000

theorem full43_checked : checkFull support43 (Nat.log 2 nextLimit) nextLimit
    recordLimit 4571424370534373130240000 = true := by decide +kernel


theorem bound47 {n : ℕ} (hn : n ∈ exceptional 47) : n ≤ recordLimit := by
  have hs : Superabundant n := hn.1
  by_cases h43 : 43 ∣ n
  · have hc : n.primeFactors ⊆ support43.toFinset := by
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      rw [show support43.toFinset = primesBelow 47 by decide +kernel]
      exact mem_primesBelow.mpr ⟨lt_of_not_ge (fun h => hn.2
        (hs.no_gap hrp (by decide) (Nat.dvd_of_mem_primeFactors hr) h)),hrp⟩
    have hf := factors_reconstruct (by decide +kernel : support43.Nodup) hs.pos.ne' hc
    have hp : ∀ p ∈ support43, Nat.Prime p := by decide +kernel
    have hT : n ≤ nextLimit := by
      by_contra! h
      have hv := hs.record (by decide : 0 < nextLimit) h
      have ht : (nextLimit,69588876143715183230976000) ∈ witnessRows360 := by decide +kernel
      have hw : fastSigma nextLimit = 69588876143715183230976000 :=
        (witnessRows360_arithmetic _ ht).2
      rw [fastSigma_eq_sigma (by decide : nextLimit ≠ 0)] at hw
      rw [hw] at hv
      have he := eulerList support43 (fun p h => (hp p h).pos) n.factorization
      rw [hf.1,hf.2] at he
      change sigma n * 1854081073152000 ≤ n * 13082761331670030 at he
      unfold nextLimit at hv
      omega
    have hpos : ∀ p ∈ support43, 0 < n.factorization p := by
      intro p h
      exact (hp p h).factorization_pos_of_dvd hs.pos.ne'
        (hs.no_gap (by decide : Nat.Prime 43) (hp p h) h43
          ((by decide +kernel : ∀ r ∈ support43, r ≤ 43) p h))
    have hord : OrderedExponents support43 n.factorization (Nat.log 2 nextLimit) := by
      apply superabundant_orderedExponents hs hp (by decide +kernel)
      intro p h
      apply Nat.le_log_of_pow_le (by decide)
      exact (Nat.pow_le_pow_left (hp p h).two_le _).trans
        ((Nat.le_of_dvd hs.pos (((hp p h).pow_dvd_iff_le_factorization hs.pos.ne').mpr
          le_rfl)).trans hT)
    have hh := fullSound support43 n.factorization _ _ _ _
      (fun p h => (hp p h).pos) hpos hord (hf.1.le.trans hT) full43_checked
    rw [hf.1,hf.2] at hh
    by_contra! h
    have hv := hs.record (by decide : 0 < recordLimit) h
    have ht : (recordLimit,4571424370534373130240000) ∈ records147 := by decide +kernel
    have hw : fastSigma recordLimit = 4571424370534373130240000 :=
      (records147_arithmetic _ ht).2
    rw [fastSigma_eq_sigma (by decide : recordLimit ≠ 0)] at hw
    rw [hw, mul_comm _ n, mul_comm (sigma n)] at hv
    exact (not_lt_of_ge (by rwa [mul_comm _ n] at hh :
      recordLimit * sigma n ≤ n * 4571424370534373130240000)) hv
  · exact smallPowerSupport (d:=43) (by decide) (by decide +kernel) ⟨hs,h43⟩

theorem bound49 {n : ℕ} (hn : n ∈ exceptional 49) : n ≤ recordLimit :=
  (exceptional_primePower_refined hasClassicalStructure (q:=7) (a:=2)
    (by decide) (by decide) hn).trans (by decide +kernel)

theorem table2 : M 2 = 1 ∧ (exceptional 2).ncard = 1 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table3 : M 3 = 4 ∧ (exceptional 3).ncard = 3 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table4 : M 4 = 6 ∧ (exceptional 4).ncard = 3 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table5 : M 5 = 48 ∧ (exceptional 5).ncard = 8 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table6 : M 6 = 4 ∧ (exceptional 6).ncard = 3 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table7 : M 7 = 720 ∧ (exceptional 7).ncard = 14 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table8 : M 8 = 1260 ∧ (exceptional 8).ncard = 9 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table9 : M 9 = 1680 ∧ (exceptional 9).ncard = 12 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table10 : M 10 = 48 ∧ (exceptional 10).ncard = 8 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table11 : M 11 = 25200 ∧ (exceptional 11).ncard = 22 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table12 : M 12 = 6 ∧ (exceptional 12).ncard = 4 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table13 : M 13 = 665280 ∧ (exceptional 13).ncard = 30 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table14 : M 14 = 720 ∧ (exceptional 14).ncard = 14 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table15 : M 15 = 48 ∧ (exceptional 15).ncard = 8 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table16 : M 16 = 27720 ∧ (exceptional 16).ncard = 15 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table17 : M 17 = 21621600 ∧ (exceptional 17).ncard = 39 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table18 : M 18 = 1680 ∧ (exceptional 18).ncard = 12 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table19 : M 19 = 1102701600 ∧ (exceptional 19).ncard = 48 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table20 : M 20 = 48 ∧ (exceptional 20).ncard = 8 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table21 : M 21 = 720 ∧ (exceptional 21).ncard = 14 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table22 : M 22 = 25200 ∧ (exceptional 22).ncard = 22 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table24 : M 24 = 1260 ∧ (exceptional 24).ncard = 9 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table25 : M 25 = 2793510720 ∧ (exceptional 25).ncard = 38 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table26 : M 26 = 665280 ∧ (exceptional 26).ncard = 30 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table27 : M 27 = 2327925600 ∧ (exceptional 27).ncard = 34 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table28 : M 28 = 720 ∧ (exceptional 28).ncard = 14 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table29 : M 29 = 6746328388800 ∧ (exceptional 29).ncard = 72 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table30 : M 30 = 48 ∧ (exceptional 30).ncard = 8 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table31 : M 31 = 195643523275200 ∧ (exceptional 31).ncard = 83 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table32 : M 32 = 80313433200 ∧ (exceptional 32).ncard = 36 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table33 : M 33 = 25200 ∧ (exceptional 33).ncard = 22 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table34 : M 34 = 21621600 ∧ (exceptional 34).ncard = 39 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table35 : M 35 = 720 ∧ (exceptional 35).ncard = 14 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table36 : M 36 = 1680 ∧ (exceptional 36).ncard = 12 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table37 : M 37 = 30324746107656000 ∧ (exceptional 37).ncard = 97 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table38 : M 38 = 1102701600 ∧ (exceptional 38).ncard = 48 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table39 : M 39 = 665280 ∧ (exceptional 39).ncard = 30 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table40 : M 40 = 1260 ∧ (exceptional 40).ncard = 11 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table41 : M 41 = 2244031211966544000 ∧ (exceptional 41).ncard = 111 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table42 : M 42 = 720 ∧ (exceptional 42).ncard = 14 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table43 : M 43 = 92005279690628304000 ∧ (exceptional 43).ncard = 122 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table44 : M 44 = 25200 ∧ (exceptional 44).ncard = 22 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table45 : M 45 = 1680 ∧ (exceptional 45).ncard = 13 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table46 : M 46 = 48886437600 ∧ (exceptional 46).ncard = 60 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table47 : M 47 = 3956227026697017072000 ∧ (exceptional 47).ncard = 133 :=
  tableResult (tableSet_exact @bound47)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table48 : M 48 = 27720 ∧ (exceptional 48).ncard = 15 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table49 : M 49 = 64115177484758400 ∧ (exceptional 49).ncard = 82 :=
  tableResult (tableSet_exact @bound49)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table50 : M 50 = 2793510720 ∧ (exceptional 50).ncard = 38 :=
  tableResult (tableSet_exact (fun _ h => smallPowerSupport (by decide) (by decide +kernel) h))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem factorRow2 : M (2) = 1 := by
  exact (table2).1.trans (by decide +kernel)

theorem factorRow3 : M (3) = 2^2 := by
  exact (table3).1.trans (by decide +kernel)

theorem factorRow4 : M (2^2) = 2 * 3 := by
  exact (table4).1.trans (by decide +kernel)

theorem factorRow5 : M (5) = 2^4 * 3 := by
  exact (table5).1.trans (by decide +kernel)

theorem factorRow7 : M (7) = 2^4 * 3^2 * 5 := by
  exact (table7).1.trans (by decide +kernel)

theorem factorRow8 : M (2^3) = 2^2 * 3^2 * 5 * 7 := by
  exact (table8).1.trans (by decide +kernel)

theorem factorRow9 : M (3^2) = 2^4 * 3 * 5 * 7 := by
  exact (table9).1.trans (by decide +kernel)

theorem factorRow11 : M (11) = 2^4 * 3^2 * 5^2 * 7 := by
  exact (table11).1.trans (by decide +kernel)

theorem factorRow13 : M (13) = 2^6 * 3^3 * 5 * 7 * 11 := by
  exact (table13).1.trans (by decide +kernel)

theorem factorRow16 : M (2^4) = 2^3 * 3^2 * 5 * 7 * 11 := by
  exact (table16).1.trans (by decide +kernel)

theorem factorRow17 : M (17) = 2^5 * 3^3 * 5^2 * 7 * 11 * 13 := by
  exact (table17).1.trans (by decide +kernel)

theorem factorRow19 : M (19) = 2^5 * 3^4 * 5^2 * 7 * 11 * 13 * 17 := by
  exact (table19).1.trans (by decide +kernel)

theorem factorRow23 : M (23) = 2^5 * 3^3 * 5^2 * 7^2 * 11 * 13 * 17 * 19 := by
  exact (table23).1.trans (by decide +kernel)

theorem factorRow25 : M (5^2) = 2^6 * 3^3 * 5 * 7 * 11 * 13 * 17 * 19 := by
  exact (table25).1.trans (by decide +kernel)

theorem factorRow27 : M (3^3) = 2^5 * 3^2 * 5^2 * 7 * 11 * 13 * 17 * 19 := by
  exact (table27).1.trans (by decide +kernel)

theorem factorRow29 : M (29) = 2^6 * 3^4 * 5^2 * 7^2 * 11 * 13 * 17 * 19 * 23 := by
  exact (table29).1.trans (by decide +kernel)

theorem factorRow31 : M (31) = 2^6 * 3^4 * 5^2 * 7^2 * 11 * 13 * 17 * 19 * 23 * 29 := by
  exact (table31).1.trans (by decide +kernel)

theorem factorRow32 : M (2^5) = 2^4 * 3^3 * 5^2 * 7 * 11 * 13 * 17 * 19 * 23 := by
  exact (table32).1.trans (by decide +kernel)

theorem factorRow37 : M (37) = 2^6 * 3^4 * 5^3 * 7^2 * 11 * 13 * 17 * 19 * 23 * 29 * 31 := by
  exact (table37).1.trans (by decide +kernel)

theorem factorRow41 : M (41) = 2^7 * 3^4 * 5^3 * 7^2 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 := by
  exact (table41).1.trans (by decide +kernel)

theorem factorRow43 : M (43) = 2^7 * 3^4 * 5^3 * 7^2 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 := by
  exact (table43).1.trans (by decide +kernel)

theorem factorRow47 : M (47) = 2^7 * 3^4 * 5^3 * 7^2 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 := by
  exact (table47).1.trans (by decide +kernel)

theorem factorRow49 : M (7^2) = 2^7 * 3^4 * 5^2 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 := by
  exact (table49).1.trans (by decide +kernel)


end SuperabundantBounds
