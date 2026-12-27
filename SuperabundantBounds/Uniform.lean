import SuperabundantBounds.FinalLimits
open Filter Real Finset
open scoped Topology
namespace SuperabundantBounds
noncomputable section
set_option maxHeartbeats 2000000


/-- For a missing power q^a, compare the largest prime with the scale.
This uses the already established unconditional limit, not theorem51. -/
theorem missing_scale {c : ℝ} (hc : 1<c) :
    ∃ N : ℕ, ∀ n : ℕ, Superabundant n → N ≤ n → ∀ x : PPInput,
      ¬ x.val ∣ n → (n.maxPrimeFac:ℝ) ≤ c*scaleSA x := by
  obtain ⟨d,hd,hd1⟩ := exists_between (show 1/c < 1 from
    (div_lt_iff₀ (zero_lt_one.trans hc)).mpr (by simpa using hc))
  have hd0 := (by positivity : (0:ℝ)<1/c).trans hd
  have hdc := (div_lt_iff₀ (zero_lt_one.trans hc)).mp hd
  obtain ⟨K,hK⟩ := eventually_atTop.mp (eventually_comap.mp
    (max_limit_verified.eventually (gt_mem_nhds hdc)))
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (theta_verified.eventually (lt_mem_nhds hd1))
  obtain ⟨N,hN⟩ := largest_grows (max K J)
  refine ⟨max N 37,fun n hn h x hnd => ?_⟩
  have hp := hN n hn (by omega)
  have hh := actualStructure hn (by omega)
  have hcut := hh.primePower_cutoff x.prime x.pos hnd
  change n.maxPrimeFac < x.val at hcut
  have hlim := (div_lt_iff₀ (scale_pos x)).mp (hK x.val (by omega) x rfl)
  have hlow := (hJ n.maxPrimeFac (by omega)).trans_le (logSandwich hn (by omega)).1
  have hlo := (lt_div_iff₀ (Nat.cast_pos.mpr hh.prime.pos)).mp hlow
  have hv : 2 ≤ x.val := x.prime.two_le.trans (Nat.le_pow x.pos)
  have he : n ≤ M x.val := (M_isGreatest hv (finite_exceptional_general
    hasClassicalStructure (by omega))).2 (show n ∈ exceptional x.val from ⟨hn,hnd⟩)
  apply le_of_mul_le_mul_left _ hd0
  rw [←mul_assoc]
  exact (hlo.trans_le (log_le_log (Nat.cast_pos.mpr hn.pos) (Nat.cast_le.mpr he))).le.trans hlim.le

theorem threshold_scaled_le (x : PPInput) :
    x.e * scaleSA x * x.vlog ≤ 1 := by
  have hq : 0<log x.q := log_pos (by exact_mod_cast x.prime.one_lt)
  have ha : (0:ℝ)<x.a := Nat.cast_pos.mpr x.pos
  have hs := x.spos
  have h : x.e * scaleSA x * x.vlog = log (1+1/x.s)*x.s := by
    unfold PPInput.e caThreshold scaleSA
    rw [←powerSum_cast_Icc,x.logs]
    unfold PPInput.s
    field_simp
  rw [h]
  apply (mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by positivity)) hs.le).trans
  rw [add_sub_cancel_left,one_div_mul_cancel hs.ne']

/-- Uniform upper estimate as encoded at (5.5), obtained after the
unrestricted limit by applying it to the first missing power. -/
theorem aeExponents_verified : AEexponents := by
  intro b hb
  obtain ⟨c,hc,hcb⟩ := exists_between hb
  have hb0 := zero_lt_one.trans hb
  obtain ⟨N,hN⟩ := missing_scale hc
  have hlim := (logOneInv (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul b
  rw [mul_one] at hlim
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hlim.eventually (lt_mem_nhds hcb))
  obtain ⟨M',hM⟩ := largest_grows J
  refine ⟨max (max N M') 2,fun n q hn h hq _ => ?_⟩
  let x : PPInput := ⟨q,n.factorization q+1,hq,Nat.succ_pos _⟩
  have hnd : ¬ x.val ∣ n := fun hd =>
    Nat.not_succ_le_self _ ((hq.pow_dvd_iff_le_factorization hn.pos.ne').mp hd)
  have hh := actualStructure hn (by omega)
  have hp1 : (1:ℝ)<n.maxPrimeFac := by exact_mod_cast hh.prime.one_lt
  have hp0 := zero_lt_one.trans hp1
  have hcut : n.maxPrimeFac < x.val := hh.primePower_cutoff x.prime x.pos hnd
  have hlog : log n.maxPrimeFac ≤ x.vlog := log_le_log hp0 (Nat.cast_le.mpr hcut.le)
  have he : 0<x.e := caThreshold_pos x.prime x.pos
  have hu := mul_le_mul (hN n hn (by omega) x hnd) hlog (log_pos hp1).le
    (mul_pos (zero_lt_one.trans hc) (scale_pos x)).le
  have hv := mul_le_mul_of_nonneg_left hu he.le
  have hw := mul_le_mul_of_nonneg_left (threshold_scaled_le x) (zero_lt_one.trans hc).le
  have ht := hJ n.maxPrimeFac (hM n hn (by omega))
  change c < b * (log (1+1/(n.maxPrimeFac:ℝ)) * n.maxPrimeFac) at ht
  change x.e ≤ b * caThreshold n.maxPrimeFac 1
  rw [thresholdOne,←mul_div_assoc,le_div_iff₀ (log_pos hp1)]
  apply le_of_mul_le_mul_right _ hp0
  linarith only [hv,hw,ht]

theorem original_transfer_verified :
    Tendsto (fun x => log (leastL x) / scaleSA x) ppTop (𝓝 1) ∧
    Tendsto (fun x => logMaxSA x / scaleSA x) ppTop (𝓝 1) :=
  theorem51_reduced aeExponents_verified

theorem tail_upper_verified (b : ℝ) (hb : 1 < b) :
    ∀ᶠ x in tailFilter, logMaxSA x / scaleSA x < b :=
  (max_limit_verified.eventually (gt_mem_nhds hb)).filter_mono inf_le_left

theorem large_upper_verified : largePowerUpper := by
  intro b hb
  apply (max_limit_verified.eventually (gt_mem_nhds hb)).filter_mono
  unfold ppTop
  apply map_le_iff_le_comap.mp
  change Tendsto PPInput.val (comap PPInput.a atTop) atTop
  apply tendsto_atTop_mono _ (tendsto_comap : Tendsto PPInput.a _ atTop)
  intro x
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left x.prime.two_le _)

end
end SuperabundantBounds
