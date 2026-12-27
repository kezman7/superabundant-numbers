module
public import SuperabundantBounds.ExceptionEnumeration
public import SuperabundantBounds.RecordVerification
@[expose] public section
namespace SuperabundantBounds
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem exceptionPredicate_multiples (an asig : ℕ) (hd : 81∣an) (u v : ℕ) : exceptionPredicate (an*u,asig*v)=true := by
  have hc : ¬CandidateFast81 (an*u) := fun h => h.1 (dvd_mul_of_dvd_left hd u)
  rw [exceptionPredicate, ite_eq_right hc]

theorem exceptional81_subset_list : exceptional 81⊆(exceptions81List.toFinset : Set ℕ) := by
  intro n hn
  have hmem := exceptional81_enumerated hn
  have hh := checkSkipping_sound exceptionPredicate 81 exceptionPredicate_multiples primes81 7 bound81 1 1 exceptions81_canonical_checked (n,sigma n) hmem
  have hc := exceptional81_candidate_fast hn
  simp only [one_mul, exceptionPredicate, ite_eq_left hc, decide_eq_true_eq] at hh
  rcases hh with h|h
  · exact List.mem_toFinset.mpr h
  · exact (not_superabundant_of_pair_certificate witnessRows360 witnessTree360 witnessRows360_arithmetic witnessTree_entries witnessRows360_one rfl h hn.1).elim

theorem exceptions81_records : ∀ n ∈ exceptions81List, n∈records147.map Prod.fst ∧ ¬81∣n := by decide +kernel

theorem exceptions81_verified : ∀ n ∈ exceptions81List, n∈exceptional 81 := by
  intro n hn
  have hh := exceptions81_records n hn
  obtain ⟨x,hx,heq⟩ := List.mem_map.mp hh.1
  exact ⟨heq ▸ records147_superabundant x hx, hh.2⟩

theorem exceptional81_exact : exceptional 81=(exceptions81List.toFinset : Set ℕ) := by
  apply Set.Subset.antisymm exceptional81_subset_list
  intro n hn
  exact exceptions81_verified n (List.mem_toFinset.mp hn)

theorem exceptions81_card : (exceptional 81).ncard=91 := by
  rw [exceptional81_exact, Set.ncard_coe_finset]
  decide +kernel

theorem M81_verified : M 81=656997434900151301756800 := by
  apply M_eq_of_last
  rw [IsLastException, exceptional81_exact]
  exact ⟨by decide +kernel, by decide +kernel⟩

end SuperabundantBounds
