module
public import SuperabundantBounds.RecordEnumeration
@[expose] public section
namespace SuperabundantBounds
set_option maxHeartbeats 0

theorem records147_superabundant : ∀ x ∈ records147, Superabundant x.1 := by
  apply records_superabundant_of_domination records147 recordTree recordLimit records147_arithmetic records147_ordered recordTree_entries records147_one records147_bounded
  intro n hn hT
  have hmem := superabundant_mem_canonicalPairs hn hT recordPrimes recordPrimes_prime recordPrimes_sorted recordPrimes_nodup (records_support hn hT)
  have hh := checkCanonical_sound recordPredicate recordPrimes (Nat.log 2 recordLimit) recordLimit 1 1 records_canonical_checked (n,sigma n) hmem
  simpa only [one_mul, recordPredicate, decide_eq_true_eq] using hh
end SuperabundantBounds
