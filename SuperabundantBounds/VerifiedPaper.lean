module
public import SuperabundantBounds.Examples
public import SuperabundantBounds.CAMinimality
public import SuperabundantBounds.Exception81
@[expose] public section
namespace SuperabundantBounds
set_option maxHeartbeats 0

theorem finite_exceptional_verified {d : ℕ} (hd : d≠0) : (exceptional d).Finite := finite_exceptional_general hasClassicalStructure hd

theorem general_upper_verified {d n : ℕ} (hd : d≠0) (hn : n∈exceptional d) : n≤d.primeFactors.sup (fun q => Uhat q (valuation d q)) := general_upper_bound hasClassicalStructure hd hn

theorem M_reduction_verified {d : ℕ} (hd : 2≤d) : M d=d.primeFactors.sup (fun q => M (q^valuation d q)) := M_primePower_reduction hasClassicalStructure hd

theorem M_upper_verified {d : ℕ} (hd : 2≤d) : M d≤d.primeFactors.sup (fun q => Uhat q (valuation d q)) := M_upper_bound hasClassicalStructure hd

theorem upper81_verified {n : ℕ} (hn : n∈exceptional 81) : n≤14980875251196792767049442300247625456000 := upper81_checked hasClassicalStructure hn

theorem upper23_verified {n : ℕ} (hn : n∈exceptional 23) : n≤55040281315035579763200000 := upper23_checked hasClassicalStructure hn

theorem M_four_verified : M 4=6 := M_four_checked hasClassicalStructure

theorem exceptional759_reduction_verified : exceptional 759=exceptional 23 := exceptional759_eq23 hasClassicalStructure

theorem M759_reduction_verified : M 759=M 23 := M759_eq_M23 hasClassicalStructure

theorem elementary_lower_verified {q a : ℕ} (hq : q.Prime) (ha : 2≤a) : elementaryLower q a≤M (q^a) := by
  obtain ⟨N,hmem,hval,_⟩ := exists_prescribed_exception (a := a) hq (by omega)
  have hN1 : N≠1 := by
    intro heq
    subst N
    simp only [Nat.factorization_one, Finsupp.zero_apply] at hval
    omega
  obtain ⟨p,hs⟩ := hasClassicalStructure N hmem.1 hN1
  exact (elementaryLower_le_witness hs hq ha hval).trans
    (le_csSup (finite_exceptional_verified (pow_ne_zero _ hq.ne_zero)).bddAbove hmem)

theorem lower81_witness_verified : 2021649740510400∈exceptional 81 := by
  have hx : (2021649740510400,12508191424512000)∈records147 := by decide +kernel
  exact ⟨records147_superabundant _ hx, by decide +kernel⟩

theorem lower23_witness_verified : 6983776800∈exceptional 23 := by
  have hx : (6983776800,37797580800)∈records147 := by decide +kernel
  exact ⟨records147_superabundant _ hx, by decide +kernel⟩

theorem lower81_verified : 2021649740510400≤M 81 := le_csSup (finite_exceptional_verified (by decide : (81:ℕ)≠0)).bddAbove lower81_witness_verified

theorem lower23_verified : 6983776800≤M 23 := le_csSup (finite_exceptional_verified (by decide : (23:ℕ)≠0)).bddAbove lower23_witness_verified
end SuperabundantBounds
