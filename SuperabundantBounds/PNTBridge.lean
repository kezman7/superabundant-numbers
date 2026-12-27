import SuperabundantBounds.AsymptoticTransfer
import PrimeNumberTheoremAnd.Consequences
open Filter Asymptotics
open scoped Topology
namespace SuperabundantBounds

theorem below_eq (n : ℕ) : primesBelow (n+1) = Nat.primesLE n := by
  ext p
  rw [mem_primesBelow, Nat.mem_primesLE,Nat.lt_succ_iff]

theorem theta_verified : thetaPNT := by
  have h := (isEquivalent_iff_tendsto_one (v:=id)
    (eventually_ne_atTop (0:ℝ))).mp chebyshev_asymptotic
  apply (h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).congr'
  apply Eventually.of_forall
  intro n
  change Chebyshev.theta n / (n:ℝ) = thetaSA n / n
  rw [Chebyshev.theta_eq_sum_primesLE_log,thetaSA,below_eq]

theorem pi_verified :
    Tendsto (fun x : ℕ => primeCount x * Real.log x / x) atTop (𝓝 1) := by
  have h := (isEquivalent_iff_tendsto_one (v := fun x : ℝ => x / Real.log x)
    (by filter_upwards [eventually_gt_atTop 1] with x hx
        exact (div_pos (zero_lt_one.trans hx) (Real.log_pos hx)).ne')).mp pi_alt'
  apply (h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).congr'
  apply Eventually.of_forall
  intro n
  change (Nat.primeCounting ⌊(n:ℝ)⌋₊:ℝ) / ((n:ℝ)/Real.log n) = primeCount n * Real.log n / n
  rw [Nat.floor_natCast,div_div_eq_mul_div,primeCount,below_eq,Nat.primesLE_card_eq_primeCounting]

end SuperabundantBounds
