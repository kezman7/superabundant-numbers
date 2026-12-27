module
public import SuperabundantBounds.Certificates
public import Mathlib.Tactic.Simproc.Factors

/-!
# Kernel-checked numerical statements

`decide` and `norm_num` generate proof terms checked by the kernel.
No `native_decide` is used. Product evaluations are not claims of
superabundance for the large integers.
-/

@[expose] public section
namespace SuperabundantBounds
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem small_superabundant_examples :
    ∀ n ∈ ([1,2,4,6,12,24,36,48,60] : List ℕ), Superabundant n := by decide

theorem old_upper_bound_counterexample :
    ∃ n, n ∈ exceptional 4 ∧ ¬n ≤ 2 := by
  exact ⟨6, by decide, by decide⟩

theorem enveloping_set_is_not_exact : exceptional 12 ≠ exceptional 9 := by
  intro heq
  have hn : 12 ∈ exceptional 9 := by decide
  rw [← heq] at hn
  exact hn.2 dvd_rfl

theorem V_four_value : V 2 2 = 6 := by decide
theorem V_eight_value : V 2 3 = 1260 := by decide
theorem V_nine_value : V 3 2 = 1680 := by decide

theorem upper81_product_value :
    Uhat 3 4 = 14980875251196792767049442300247625456000 := by decide

theorem upper23_product_value : Uhat 23 1 = 55040281315035579763200000 := by decide

theorem upper81_checked (classicalStructure : HasClassicalStructure) {n : ℕ}
    (hn : n ∈ exceptional 81) : n ≤ 14980875251196792767049442300247625456000 := by
  have hh := exceptional_primePower_refined classicalStructure
    (q := 3) (a := 4) Nat.prime_three (by decide) (by simpa using hn)
  rwa [upper81_product_value] at hh

theorem upper23_checked (classicalStructure : HasClassicalStructure) {n : ℕ}
    (hn : n ∈ exceptional 23) : n ≤ 55040281315035579763200000 := by
  have hh := exceptional_primePower_refined classicalStructure
    (q := 23) (a := 1) (by decide) (by decide) (by simpa using hn)
  rwa [upper23_product_value] at hh

theorem lower81_product_value :
    2^6 * 3^3 * 5^2 * 7^2 * 11 * 13 * 17 * 19 * 23 * 29 * 31 =
      (2021649740510400 : ℕ) := by norm_num

theorem lower23_product_value :
    2^5 * 3^3 * 5^2 * 7 * 11 * 13 * 17 * 19 = (6983776800 : ℕ) := by norm_num

theorem maximum81_factorization_value :
    2^7 * 3^3 * 5^2 * 7^2 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 =
      (656997434900151301756800 : ℕ) := by norm_num

theorem maximum759_factorization_value :
    2^5 * 3^3 * 5^2 * 7^2 * 11 * 13 * 17 * 19 = (48886437600 : ℕ) := by norm_num

theorem elementary81_value : elementaryLower 3 4 = 216 := by decide

theorem exceptional759_eq23 (classicalStructure : HasClassicalStructure) :
    exceptional 759 = exceptional 23 := by
  have hs : Squarefree 759 := by
    rw [Nat.squarefree_iff_nodup_primeFactorsList (by decide : 759 ≠ 0)]
    norm_num
  have hfac : Nat.primeFactors 759 = {3, 11, 23} := by norm_num [Nat.primeFactors]
  apply exceptional_squarefree classicalStructure (by decide) hs
  · rw [hfac]
    decide
  · rw [hfac]
    decide

theorem M759_eq_M23 (classicalStructure : HasClassicalStructure) : M 759 = M 23 := by
  unfold M
  rw [exceptional759_eq23 classicalStructure]

theorem M_four_checked (classicalStructure : HasClassicalStructure) : M 4 = 6 := by
  apply M_eq_of_last
  refine ⟨by decide, fun n hn => ?_⟩
  have hh := exceptional_primePower_refined classicalStructure
    (q := 2) (a := 2) Nat.prime_two (by decide) (by simpa using hn)
  have hu : Uhat 2 2 = 6 := by decide
  rwa [hu] at hh

end SuperabundantBounds
