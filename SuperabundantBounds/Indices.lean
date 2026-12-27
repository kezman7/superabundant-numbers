import SuperabundantBounds.Prices
open Filter Real Finset
open scoped Topology
namespace SuperabundantBounds
noncomputable section
set_option maxHeartbeats 2000000

/-- Rounding the two auxiliary exponents costs o(1) on the scaled gap.
The variable t will be the cube root of the prescribed exponent. -/
theorem indices {b c d : ℝ} (hc : 1<c) (hcb : c<b) (hd : 1<d*c) :
    ∀ᶠ t : ℝ in atTop, ∃ i j : ℕ, 20 ≤ (i:ℝ) ∧ i ≤ j ∧
      (j:ℝ) ≤ 2*t^2 ∧ t^2/2 ≤ (i:ℝ) ∧
      (1/((i:ℝ)-6) - 1/((j:ℝ)+12))*t^3 ≤ b ∧
      1 ≤ (1/(i:ℝ)-1/(j:ℝ))*t^3*d := by
  let I (t : ℝ) := ⌊t^2⌋₊
  let K (t : ℝ) := ⌊c*t⌋₊
  let J (t : ℝ) := I t + K t
  have hc0 := zero_lt_one.trans hc
  have ht : Tendsto (fun t : ℝ => t^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hI : Tendsto (fun t => (I t:ℝ)/t^2) atTop (𝓝 1) := tendsto_nat_floor_div_atTop.comp ht
  have hK : Tendsto (fun t => (K t:ℝ)/t) atTop (𝓝 c) := by
    have h := (tendsto_nat_floor_div_atTop.comp
      (tendsto_id.const_mul_atTop hc0)).mul_const c
    rw [one_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with t h
    change (K t:ℝ)/(c*t)*c = _
    field_simp
  have hJ : Tendsto (fun t => (J t:ℝ)/t^2) atTop (𝓝 1) := by
    have h := hI.add (hK.div_atTop tendsto_id)
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with t ht'
    simp only [J,Nat.cast_add,id_eq]
    field_simp
  have hU := (hK.add ((tendsto_const_nhds (x:=(18:ℝ))).div_atTop (tendsto_id (α:=ℝ)))).div
    ((hI.sub ((tendsto_const_nhds (x:=(6:ℝ))).div_atTop ht)).mul
      (hJ.add ((tendsto_const_nhds (x:=(12:ℝ))).div_atTop ht))) (by norm_num)
  have hV := (hK.div (hI.mul hJ) (by norm_num)).const_mul d
  norm_num at hU hV
  filter_upwards [hU.eventually (gt_mem_nhds hcb),hV.eventually (lt_mem_nhds hd),
    hI.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1)),
    hJ.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
    ht.eventually (eventually_gt_atTop 40),eventually_gt_atTop 0] with t hu hv hi hj hs ht0
  have ht2 := pow_pos ht0 2
  have hil := (lt_div_iff₀ ht2).mp hi
  have hij : I t ≤ J t := Nat.le_add_right _ _
  have hi0 : (20:ℝ) ≤ I t := by linarith
  have hj0 : (I t:ℝ) ≤ J t := Nat.cast_le.mpr hij
  have he : (K t:ℝ) = (J t:ℝ)-I t := by simp [J]
  simp only [Pi.div_apply,he] at hu hv
  refine ⟨I t,J t,hi0,hij,((div_lt_iff₀ ht2).mp hj).le,by linarith,?_,?_⟩
  · apply le_trans _ hu.le
    have h1 : (I t:ℝ)-6 ≠ 0 := by linarith
    have h2 : (J t:ℝ)+12 ≠ 0 := by linarith
    rw [←sub_div,←add_div,←add_div]
    exact le_of_eq (by field_simp; ring)
  · apply hv.le.trans
    have h1 : (I t:ℝ) ≠ 0 := by linarith
    have h2 : (J t:ℝ) ≠ 0 := by linarith
    exact le_of_eq (by field_simp)

theorem p_lower {d : ℝ} (hd : d < 1) :
    ∀ᶠ x in ppTop, d * x.vlog ≤ log (pMax x) := by
  obtain ⟨N,hN⟩ := aeSeven_verified 2 (by norm_num)
  filter_upwards [(max_grows theta_verified).eventually (eventually_ge_atTop N),
    lowerEstimate theta_verified (1/2) (by norm_num),
    (logScaled (1/4) (by norm_num)).eventually (lt_mem_nhds hd)] with x hn hl hg
  have hu : log (leastL x) ≤ 2 * (pMax x:ℝ) :=
    (log_le_log (Nat.cast_pos.mpr (leastL_spec x).1.1.1) (Nat.cast_le.mpr (maxSpec x).2)).trans
      (hN _ (maxSpec x).1.1 hn)
  exact ((lt_div_iff₀ x.vpos).mp hg).le.trans (log_le_log (by have := scale_pos x; positivity)
    (by linarith [(lt_div_iff₀ (scale_pos x)).mp hl]))


theorem budget (N : ℝ) :
    ∀ᶠ t : ℝ in atTop, 1000 ≤ t ∧ N ≤ 2*t^2 ∧
      log (2*t^2+8) ≤ t/10 ∧ 2*(2*t^2)^2 ≤ (t/10)^8 := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h' := (tendsto_const_nhds (x:=log 3)).div_atTop (tendsto_id (α:=ℝ))
  have hlim := h'.add (h.const_mul 2)
  norm_num at hlim
  filter_upwards [eventually_ge_atTop 1000,eventually_ge_atTop N,
    hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/10))] with t ht hn hl
  have ht0 : 0<t := by linarith
  refine ⟨ht,by nlinarith,?_,?_⟩
  · apply (log_le_log (by positivity : 0<2*t^2+8) (show 2*t^2+8 ≤ 3*t^2 by nlinarith)).trans
    rw [log_mul (by norm_num) (by positivity), log_pow]
    norm_num at hl ⊢
    rw [←mul_div_assoc,←add_div,div_lt_iff₀ ht0] at hl
    linarith
  · have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1000) ht 4
    have ht' := pow_pos ht0 4
    linarith [mul_le_mul_of_nonneg_right hu (pow_nonneg ht0.le 4)]

end
end SuperabundantBounds
