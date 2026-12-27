import SuperabundantBounds.Geometry
open Filter Real Finset
open scoped Topology
namespace SuperabundantBounds
noncomputable section
set_option maxHeartbeats 2000000


theorem windows_verified : WindowInput := by
  intro b hb
  obtain ⟨c,hc,hcb⟩ := exists_between hb
  have hc0 := zero_lt_one.trans hc
  obtain ⟨d,hd,hd1⟩ := exists_between (max_lt (by norm_num : (1:ℝ)/2<1)
    (show 1/c<1 from (div_lt_iff₀ hc0).mpr (by simpa using hc)))
  obtain ⟨hd2,hdc⟩ := max_lt_iff.mp hd
  have hdc' := (div_lt_iff₀ hc0).mp hdc
  refine ⟨8, fun N => ?_⟩
  have ht : tailFilter ≤ ppTop := inf_le_left
  have ha : Tendsto PPInput.a tailFilter atTop := by
    apply tendsto_atTop.mpr
    intro k
    have h : tailFilter ≤ Filter.principal (tailRegion k) :=
      inf_le_right.trans (iInf_le _ k)
    exact (show ∀ᶠ x in Filter.principal (tailRegion k), k ≤ x.a from
      eventually_principal.mpr fun x hx => hx.1.le).filter_mono h
  let t := fun x : PPInput => (x.a:ℝ)^((3:ℝ)⁻¹)
  have hg : Tendsto t tailFilter atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3⁻¹)).comp (tendsto_natCast_atTop_atTop.comp ha)
  filter_upwards [hg.eventually (budget N), hg.eventually (indices hc hcb hdc'),
    (p_lower hd1).filter_mono ht,
    ((max_grows theta_verified).eventually (eventually_gt_atTop 1)).filter_mono ht] with x h hi hp hn
  obtain ⟨ht0,hN,hl,hw⟩ := h
  obtain ⟨i,j,h1,h2,h3,h4,h5,h6⟩ := hi
  have he : t x ^ 3 = (x.a:ℝ) := by
    simpa [t] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg x.a : (0:ℝ) ≤ x.a) (by decide : (3:ℕ)≠0)
  have hp' : 1 < pMax x := (Nat.prime_maxPrimeFac_of_one_lt hn).one_lt
  obtain ⟨G⟩ := make_geometry x b N d (t x) i j ht0 hN hl hw he h1 h2 h3 h4 h5 h6 hd2.le hd1.le hp hp'
  exact geom_ready G

theorem pairs_verified : PairInput := pairs_from_windows windows_verified

theorem max_limit_verified :
    Tendsto (fun x => logMaxSA x / scaleSA x) ppTop (𝓝 1) :=
  (limits_of_pairs pairs_verified).1

theorem theorem51_verified :
    Tendsto (fun x => log (leastL x) / scaleSA x) ppTop (𝓝 1) ∧
    Tendsto (fun x => logMaxSA x / scaleSA x) ppTop (𝓝 1) :=
  ⟨leastL_limit,max_limit_verified⟩

theorem corollary52_verified :
    Tendsto (fun d : ℕ => log (M d) / factorMaximum scaleSA d) atTop (𝓝 1) :=
  (limits_of_pairs pairs_verified).2

theorem logarithms_verified :
    Tendsto (fun x => log (leastL x) / log (M x.val)) ppTop (𝓝 1) := by
  have h := leastL_limit.div max_limit_verified one_ne_zero
  rw [div_one] at h
  apply h.congr'
  exact Eventually.of_forall fun x => div_div_div_cancel_right₀ (scale_pos x).ne' _ _

end
end SuperabundantBounds
