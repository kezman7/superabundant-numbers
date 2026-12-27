import PrimeNumberTheoremAnd.MediumPNT
import SuperabundantBounds.DirectLimits
open Filter Asymptotics Real Finset
open scoped Topology Chebyshev
namespace SuperabundantBounds
noncomputable section
set_option maxHeartbeats 1600000

def QuantPNT : Prop := ∃ c : ℝ, 0<c ∧
    (ψ - id) =O[atTop] fun x : ℝ => x * exp (-c * (log x)^((1:ℝ)/10))

theorem log_power_small (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => (log x)^k / x^b) atTop (𝓝 0) := by
  simpa using (isLittleO_log_rpow_rpow_atTop (k:ℝ) hb).tendsto_div_nhds_zero

theorem decay_small (k : ℕ) {c : ℝ} (hc : 0<c) :
    Tendsto (fun x : ℝ => (log x)^k * exp (-c * (log x)^((1:ℝ)/10))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10*(k:ℝ)) c hc).comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp tendsto_log_atTop)
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with x hx
  simp only [Function.comp_apply,←Real.rpow_mul (Real.log_pos hx).le,
    show (1:ℝ)/10*(10*k)=k by ring, Real.rpow_natCast]

theorem theta_error (pnt : QuantPNT) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, |θ x - x| * (log x)^k ≤ x := by
  obtain ⟨c,hc,H⟩ := pnt
  obtain ⟨C,hC,h⟩ := isBigO_iff'.mp H
  obtain ⟨D,hD,h'⟩ := isBigO_iff'.mp Chebyshev.isBigO_psi_sub_theta_sqrt
  have hlim := ((decay_small k hc).const_mul C).add
    ((log_power_small k (by norm_num : (0:ℝ)<1/2)).const_mul D)
  simp only [mul_zero,add_zero] at hlim
  filter_upwards [h,h',hlim.eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop 1] with x hu hv hw hx
  have hx0 : 0<x := by linarith
  have hl := log_pos hx
  simp only [Pi.sub_apply,id_eq,Real.norm_eq_abs,abs_of_pos (mul_pos hx0 (exp_pos _)),
    abs_of_nonneg (sqrt_nonneg x)] at hu hv
  rw [←Real.sqrt_eq_rpow] at hw
  have hp := Real.sqrt_pos.mpr hx0
  have hh := mul_le_mul_of_nonneg_right hw.le hx0.le
  conv_rhs at hh => rw [one_mul]
  have he : log x ^ k / √x * x = log x ^ k * √x := by
    field_simp
    rw [Real.sq_sqrt hx0.le]
  rw [add_mul,mul_assoc D,he] at hh
  apply (mul_le_mul_of_nonneg_right (show |θ x-x| ≤ C*(x*exp (-c*(log x)^((1:ℝ)/10))) + D*√x by
    linarith [abs_sub_le (θ x) (ψ x) x, abs_sub_comm (θ x) (ψ x)]) (pow_nonneg hl.le k)).trans
  linarith only [hh]


theorem window_count {x y : ℝ} (hx : 1<x) (hy : x≤y) (m : ℕ)
    (hd : m*log y ≤ θ y - θ x) :
    ∃ S : Finset ℕ, S.card=m ∧ ∀ r ∈ S, Nat.Prime r ∧ x<r ∧ (r:ℝ)≤y := by
  let T := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
  have he : ∑ r ∈ T, log r = θ y - θ x := by
    rw [Chebyshev.theta_eq_theta_coe_floor y,Chebyshev.theta_eq_theta_coe_floor x,
      Chebyshev.theta_eq_sum_primesLE_log,Chebyshev.theta_eq_sum_primesLE_log,eq_sub_iff_add_eq]
    exact Finset.sum_sdiff (Nat.primesLE_mono (Nat.floor_mono hy))
  have hs : ∀ r ∈ T, Nat.Prime r ∧ x<r ∧ (r:ℝ)≤y := by
    intro r hr
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hr
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp ha
    exact ⟨hp,Nat.lt_of_floor_lt (lt_of_not_ge fun h => hb (Nat.mem_primesLE.mpr ⟨h,hp⟩)),
      (Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith))⟩
  have h : m ≤ T.card := by
    have hle := sum_le_sum (s:=T) (f:=fun r : ℕ => log r) (g:=fun _ => log y)
      (fun r hr => log_le_log (Nat.cast_pos.mpr (hs r hr).1.pos) (hs r hr).2.2)
    rw [he,sum_const,nsmul_eq_mul] at hle
    exact Nat.cast_le (α:=ℝ) |>.mp (le_of_mul_le_mul_right (hd.trans hle) (log_pos (hx.trans_le hy)))
  obtain ⟨S,hS,hm⟩ := exists_subset_card_eq h
  exact ⟨S,hm,fun r hr => hs r (hS hr)⟩

theorem short_primes (pnt : QuantPNT) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ m : ℕ, (m:ℝ) ≤ (log x)^k →
      ∃ S : Finset ℕ, S.card=m ∧ ∀ r ∈ S, Nat.Prime r ∧ x<r ∧
        (r:ℝ) ≤ (1+1/(log x)^k)*x := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (theta_error pnt (k+1))
  have h := log_power_small (2*k+1) (by norm_num : (0:ℝ)<1)
  simp only [Real.rpow_one] at h
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 2,
    tendsto_log_atTop.eventually (eventually_gt_atTop 6),
    h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with x hn hx hl ht m hm
  have hx0 : 0<x := by linarith
  have hl0 : 0<log x := by linarith
  let y := (1+1/(log x)^k)*x
  have hxy : x≤y := le_mul_of_one_le_left hx0.le (by simp; positivity)
  have hy : y≤2*x := by
    apply mul_le_mul_of_nonneg_right _ hx0.le
    have := one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (show 1≤log x by linarith) (n:=k))
    linarith
  have hl' := log_le_log hx0 hxy
  have hly : log y ≤ 2*log x := by
    have := log_le_log (hx0.trans_le hxy) (hy.trans (mul_le_mul_of_nonneg_right hx.le hx0.le))
    rw [log_mul hx0.ne' hx0.ne'] at this
    linarith
  apply window_count (by linarith : 1<x) hxy
  have ha := hN x hn
  have hb := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0.le hl' (k+1))
    (abs_nonneg (θ y-y))).trans (hN y (hn.trans hxy))
  have he : y * (log x)^k = x * (log x)^k + x := by unfold y; field_simp
  rw [div_lt_iff₀ hx0, pow_succ, Nat.mul_comm 2 k, pow_mul, pow_two] at ht
  rw [pow_succ] at ha hb
  apply le_of_mul_le_mul_right _ (pow_pos hl0 k)
  have hu := mul_le_mul hm hly (by linarith) (pow_nonneg hl0.le k)
  have h1 : |θ x-x| *(log x)^k ≤ x/6 := by
    linarith [mul_le_mul_of_nonneg_left hl.le (mul_nonneg (abs_nonneg (θ x-x)) (pow_nonneg hl0.le k))]
  have h2 : |θ y-y| *(log x)^k ≤ x/3 := by
    linarith [mul_le_mul_of_nonneg_left hl.le (mul_nonneg (abs_nonneg (θ y-y)) (pow_nonneg hl0.le k))]
  linarith only [he,ht,h1,h2,mul_le_mul_of_nonneg_right hu (pow_nonneg hl0.le k),
    mul_le_mul_of_nonneg_right (le_abs_self (θ x-x)) (pow_nonneg hl0.le k),
    mul_le_mul_of_nonneg_right (neg_le_abs (θ y-y)) (pow_nonneg hl0.le k)]

theorem small_growth (k : ℕ) {d : ℝ} (hd : 1<d) :
    ∀ᶠ q : ℝ in atTop, ∀ a : ℕ, (a:ℝ) ≤ (log q)^k →
      let u := 1+1/(log q)^(k+1)
      1 < u ∧ u^a ≤ d ∧ u^(a-1)*(a:ℝ)<q ∧ (a:ℝ) ≤ (log q)^(k+1) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_log_atTop)
  rw [exp_zero] at h
  have h' := (log_power_small k (by norm_num : (0:ℝ)<1)).const_mul d
  simp only [mul_zero,Real.rpow_one] at h'
  filter_upwards [h.eventually (gt_mem_nhds hd),h'.eventually (gt_mem_nhds zero_lt_one),
    tendsto_log_atTop.eventually (eventually_gt_atTop 1),eventually_gt_atTop 1] with q he hq hl hq' a ha
  have hl0 : 0<log q := by linarith
  let u := 1+1/(log q)^(k+1)
  have hu : 1<u := by unfold u; simp; positivity
  have hu0 : 0<u := by linarith
  have hua : u^a ≤ d := by
    change exp (1/log q) < d at he
    apply le_trans _ he.le
    rw [←log_le_log_iff (pow_pos hu0 a) (exp_pos _),log_exp,log_pow]
    have ht := log_le_sub_one_of_pos hu0
    unfold u at ht
    rw [add_sub_cancel_left] at ht
    exact (mul_le_mul ha ht (log_pos hu).le (by positivity)).trans (by rw [pow_succ]; field_simp; exact le_rfl)
  refine ⟨hu,hua,?_,ha.trans (pow_le_pow_right₀ hl.le (Nat.le_succ _))⟩
  rw [←mul_div_assoc,div_lt_iff₀ (by linarith : 0<q),one_mul] at hq
  exact (mul_le_mul ((pow_le_pow_right₀ hu.le (Nat.sub_le a 1)).trans hua) ha
    (Nat.cast_nonneg _) (by linarith)).trans_lt hq

theorem growing_prime (k : ℕ) {c : ℝ} (hc : 1<c) :
    ∀ᶠ x in ppTop, (x.a:ℝ) ≤ (log x.q)^k → (pMax x:ℝ) ≤ c*scaleSA x := by
  obtain ⟨d,hd,hdc⟩ := exists_between hc
  obtain ⟨e,he,hed⟩ := exists_between hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((small_growth k he).and (short_primes MediumPNT (k+1)))
  obtain ⟨K,hK⟩ := exists_nat_gt ((d+1)/(d-e))
  obtain ⟨R,hR⟩ := exists_nat_gt (max 1 N)
  obtain ⟨J,hJ⟩ := exists_nat_gt ((log R)^k)
  filter_upwards [(tendsto_comap : Tendsto PPInput.val ppTop atTop).eventually
    (eventually_gt_atTop (R^J)),(max_grows theta_verified).eventually (eventually_gt_atTop 1),
    scale_grows.eventually (eventually_gt_atTop 1),
    (show ∀ᶠ x in ppTop, x.a ≤ K → (pMax x:ℝ) ≤ c*scaleSA x from by
      clear hK
      induction K with
      | zero => exact Eventually.of_forall fun x h => by have := x.pos; omega
      | succ K ih =>
        filter_upwards [ih,fixed_upper (K+1) (by omega) hc] with x hi hf h
        rcases eq_or_lt_of_le h with h|h
        · exact hf h
        · exact hi (by omega))] with x hx hn hs hb ha
  have hq : R < x.q := by
    by_contra! h
    have h1 := log_le_log (Nat.cast_pos.mpr x.prime.pos) (Nat.cast_le.mpr h)
    have h2 := (ha.trans (pow_le_pow_left₀ (log_natCast_nonneg _) h1 k)).trans_lt hJ
    have h3 : x.a < J := by exact_mod_cast h2
    exact hx.not_ge ((Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right
      (by exact_mod_cast (zero_lt_one.trans ((le_max_left _ _).trans_lt hR))) h3.le))
  have hq' : N ≤ (x.q:ℝ) := ((le_max_right _ _).trans hR.le).trans (Nat.cast_le.mpr hq.le)
  obtain ⟨hg,hpr⟩ := hN x.q hq'
  obtain ⟨hu,hua,hsize,ham⟩ := hg x.a ha
  let u := 1+1/(log x.q)^(k+1)
  have hm : x.a-1+1=x.a*1 := by have := x.pos; omega
  obtain ⟨A,hA,hA'⟩ := hpr (x.a-1) ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans ham)
  by_contra! hp
  have hp' : d*scaleSA x < (pMax x:ℝ) :=
    (mul_lt_mul_of_pos_right hdc (scale_pos x)).trans hp
  have hcost := scale_exchange (maxSpec x).1.1 x (maxSpec x).1.2 A {pMax x} hu
    (mul_pos (zero_lt_one.trans hd) (scale_pos x))
    (fun r hr => ⟨(hA' r hr).1,Nat.cast_lt.mp (hA' r hr).2.1,(hA' r hr).2.2⟩)
    (by intro r hr; rw [mem_singleton.mp hr]; exact ⟨Nat.prime_maxPrimeFac_of_one_lt hn,hp',le_rfl⟩)
    hn (by rw [hA,card_singleton]; exact exchange_size x hm hu hd (by rwa [pow_one]))
  rw [hA,card_singleton,Nat.cast_one,one_mul,Nat.cast_sub x.pos,Nat.cast_one] at hcost
  have hv : x.s = scaleSA x * x.a := by
    unfold scaleSA PPInput.s
    rw [div_mul_cancel₀ _ (Nat.cast_pos.mpr x.pos).ne']
  have hsmall : x.a ≤ K := by
    by_contra! h
    have he' := (div_lt_iff₀ (sub_pos.mpr hed)).mp (hK.trans (Nat.cast_lt.mpr h))
    have hh := mul_lt_mul_of_pos_right he' (scale_pos x)
    have hle := mul_le_mul_of_nonneg_right hua x.spos.le
    rw [hv] at hle hcost
    linarith only [hle,hcost,hh,hs]
  exact hp.not_ge (hb hsmall)

def growthRange (k : ℕ) (x : PPInput) : Prop := (x.a:ℝ) ≤ (log x.q)^k

theorem growing_upper (k : ℕ) {b : ℝ} (hb : 1<b) :
    ∀ᶠ x in ppTop, growthRange k x → logMaxSA x / scaleSA x < b := by
  obtain ⟨c,hc,hcb⟩ := exists_between hb
  have hc0 : 0 < c := by linarith
  obtain ⟨a,ha,hab⟩ := exists_between ((one_lt_div hc0).mpr hcb)
  obtain ⟨N,hN⟩ := aeSeven_verified a ha
  filter_upwards [growing_prime k hc,
    (max_grows theta_verified).eventually (eventually_ge_atTop N)] with x hx h he
  apply (div_lt_iff₀ (scale_pos x)).mpr
  exact ((hN _ (maxSpec x).1.1 h).trans
    (mul_le_mul_of_nonneg_left (hx he) (by linarith))).trans_lt
    (by rw [←mul_assoc]; exact mul_lt_mul_of_pos_right ((lt_div_iff₀ hc0).mp hab) (scale_pos x))

theorem growing_limit (k : ℕ) :
    Tendsto (fun x => logMaxSA x / scaleSA x) (ppTop ⊓ Filter.principal {x | growthRange k x}) (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    apply Eventually.filter_mono inf_le_left
    filter_upwards [lowerEstimate theta_verified b hb] with x hx
    exact hx.trans_le (div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr (leastL_spec x).1.1.1)
        (Nat.cast_le.mpr (maxSpec x).2)) (scale_pos x).le)
  · intro b hb
    exact eventually_inf_principal.mpr (growing_upper k hb)

theorem growing_general (k : ℕ) :
    Tendsto (fun d : ℕ => Real.log (M d) / factorMaximum scaleSA d)
      (atTop ⊓ Filter.principal {d : ℕ | ∀ q ∈ d.primeFactors, d.factorization q ≤ k ∨ (d.factorization q:ℝ) ≤ (log q)^k}) (𝓝 1) := by
  classical
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact (general_lower hb).filter_mono inf_le_left
  · intro b hb
    apply eventually_inf_principal.mpr
    have hunion : ∀ᶠ x in ppTop, (x.a ≤ k ∨ growthRange k x) → logMaxSA x/scaleSA x < b := by
      filter_upwards [bounded_upper k hb, growing_upper k hb] with x h₁ h₂ using Or.rec h₁ h₂
    obtain ⟨j,hk⟩ := eventually_atTop.1 (eventually_comap.mp hunion)
    obtain ⟨B,hB⟩ := ((smallInputs_finite j).image logMaxSA).bddAbove
    filter_upwards [factorMaximum_grows.eventually (eventually_gt_atTop B),
      eventually_gt_atTop 1] with d hd h hK
    rw [←factorMaximum_log h]
    rw [factorMaximum,dite_eq_left h] at hd
    obtain ⟨x,hx,he⟩ := exists_mem_eq_sup' (factorInputs_ne h) logMaxSA
    rw [factorMaximum,factorMaximum,dite_eq_left h,dite_eq_left h,he]
    have hs := le_sup' scaleSA hx
    have hp := (scale_pos x).trans_le hs
    apply (div_lt_iff₀ hp).mpr
    have ha : x.a ≤ k ∨ growthRange k x := by
      obtain ⟨q,_,rfl⟩ := mem_image.mp hx
      exact hK q.val q.property
    by_cases H : j ≤ x.val
    · exact ((div_lt_iff₀ (scale_pos x)).mp (hk _ H x rfl ha)).trans_le
        (mul_le_mul_of_nonneg_left hs (by linarith))
    · have hu : logMaxSA x ≤ B := hB (Set.mem_image_of_mem _ (show x.val ≤ j by omega))
      exact (hu.trans_lt hd).trans (by simpa only [one_mul] using mul_lt_mul_of_pos_right hb hp)

/-- Only the region in which the exponent eventually dominates every
fixed power of log q (and every constant) remains. -/
def tailRegion (k : ℕ) : Set PPInput :=
  {x | k < x.a ∧ (log x.q)^k < (x.a:ℝ)}

theorem tail_nested {i j : ℕ} (h : i ≤ j) : tailRegion j ⊆ tailRegion i := by
  intro x hx
  refine ⟨h.trans_lt hx.1,?_⟩
  rcases le_total 1 (log x.q) with hl|hl
  · exact (pow_le_pow_right₀ hl h).trans_lt hx.2
  by_cases hj : j=0
  · have hi : i=j := by omega
    rw [hi]
    exact hx.2
  have ha : 1 < x.a := by have := hx.1; omega
  exact (pow_le_one₀ (log_natCast_nonneg _) hl).trans_lt (by exact_mod_cast ha)

def tailFilter : Filter PPInput := ppTop ⊓ ⨅ k : ℕ, Filter.principal (tailRegion k)

theorem upper_from_tail
    (ht : ∀ b : ℝ, 1 < b → ∀ᶠ x in tailFilter, logMaxSA x / scaleSA x < b) :
    Tendsto (fun x => logMaxSA x / scaleSA x) ppTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [lowerEstimate theta_verified b hb] with x hx
    exact hx.trans_le (div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr (leastL_spec x).1.1.1)
        (Nat.cast_le.mpr (maxSpec x).2)) (scale_pos x).le)
  · intro b hb
    have h := ht b hb
    unfold tailFilter at h
    rw [inf_iInf] at h
    have hm : Antitone (fun k : ℕ => ppTop ⊓ Filter.principal (tailRegion k)) :=
      fun i j hij => inf_le_inf_left _ (Filter.principal_mono.mpr (tail_nested hij))
    obtain ⟨k,hk⟩ := (mem_iInf_of_directed hm.directed_ge {x | logMaxSA x / scaleSA x < b}).mp h
    change ∀ᶠ x in ppTop ⊓ Filter.principal (tailRegion k), logMaxSA x / scaleSA x < b at hk
    filter_upwards [eventually_inf_principal.mp hk,bounded_upper k hb,growing_upper k hb]
      with x hr hl hg
    rcases le_or_gt x.a k with ha|ha
    · exact hl ha
    rcases le_or_gt (x.a:ℝ) ((log x.q)^k) with hq|hq
    · exact hg hq
    exact hr ⟨ha,hq⟩

end
end SuperabundantBounds
