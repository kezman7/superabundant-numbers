module
public import SuperabundantBounds.RecordData
@[expose] public section
namespace SuperabundantBounds
open Finset
set_option maxHeartbeats 0
def recordLimit : ℕ := 656997434900151301756800
def recordPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
theorem recordPrimes_prime : ∀ p ∈ recordPrimes, p.Prime := by decide +kernel
theorem recordPrimes_sorted : recordPrimes.Pairwise (· < ·) := by decide +kernel
theorem recordPrimes_nodup : recordPrimes.Nodup := by decide +kernel
theorem recordPrimes_set : recordPrimes.toFinset=primesBelow 67 := by decide +kernel

theorem records_support {n : ℕ} (hn : Superabundant n) (hT : n≤recordLimit) : n.primeFactors⊆recordPrimes.toFinset := by
  intro r hr
  rw [recordPrimes_set]
  have hprime := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  apply mem_primesBelow.mpr
  refine ⟨?_,hprime⟩
  by_contra hbad
  have hr67 : 67≤r := by omega
  have hd : (∏ q ∈ primesBelow 68, q^1)∣n := by
    apply prime_product_dvd_of_exponents
    intro q hq
    have hqp := (mem_primesBelow.mp hq).2
    have hqle : q≤r := by have := (mem_primesBelow.mp hq).1; omega
    exact hqp.factorization_pos_of_dvd (Nat.ne_of_gt hn.pos) (hn.no_gap hprime hqp hrd hqle)
  have hpval : (∏ q ∈ primesBelow 68, q^1)=7858321551080267055879090 := by decide +kernel
  have hle := Nat.le_of_dvd hn.pos hd
  rw [hpval] at hle
  change n≤656997434900151301756800 at hT
  omega

def recordPredicate (x : ℕ × ℕ) : Bool := decide (DominatesPair (recordTree.lookup x.1 (1,1)) x)
end SuperabundantBounds
