module
public import SuperabundantBounds.ClassicalProofs
public import SuperabundantBounds.CAMinimality
public import SuperabundantBounds.Refinements

@[expose] public section
namespace SuperabundantBounds
open Finset Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 350000
open scoped Classical

/-! Proposition 5.3. All prime sums count primes up to and including x. -/
def primeCount (x : ℕ) : ℝ := ((primesBelow (x+1)).card : ℝ)
def thetaSA (x : ℕ) : ℝ := ∑ r ∈ primesBelow (x+1), Real.log r
def unitsSA (n : ℕ) : ℕ := (n.primeFactors.filter (fun r => n.factorization r = 1)).card

theorem saSupport {n : ℕ} (hn : Superabundant n) (h : 1 < n) :
    n.primeFactors = primesBelow (n.maxPrimeFac+1) := by
  ext r
  rw [Nat.mem_primeFactors, mem_primesBelow]
  constructor
  · rintro ⟨hp,hd,hn0⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_maxPrimeFac hn0 hp hd),hp⟩
  · rintro ⟨hl,hp⟩
    exact ⟨hp,hn.no_gap (Nat.prime_maxPrimeFac_of_one_lt h) hp Nat.maxPrimeFac_dvd
      (Nat.le_of_lt_succ hl),hn.pos.ne'⟩

theorem log_factor_sum {n : ℕ} (hn : 0 < n) :
    Real.log n = ∑ r ∈ n.primeFactors, (n.factorization r : ℝ) * Real.log r := by
  have he : (n : ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn.ne'
  conv => lhs; rw [he]
  rw [Real.log_prod (fun r hr => pow_ne_zero _
    (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hr).ne_zero))]
  simp only [Real.log_pow]

/-- Charging two copies of each log prime to log n, with one
extra copy budgeted for each unit exponent, avoids a square-root split. -/
theorem unit_bounds {n : ℕ} (hn : Superabundant n) (h : 1 < n) :
    2 * thetaSA n.maxPrimeFac - Real.log n ≤
      (unitsSA n:ℝ) * Real.log n.maxPrimeFac ∧
    (unitsSA n:ℝ) ≤ primeCount n.maxPrimeFac := by
  unfold unitsSA primeCount thetaSA
  rw [←saSupport hn h]
  refine ⟨?_, by exact_mod_cast card_filter_le _ _⟩
  rw [sub_le_iff_le_add, log_factor_sum hn.pos, ←nsmul_eq_mul, ←sum_const]
  rw [sum_filter, ←sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro r hr
  obtain ⟨hp,hd,hn0⟩ := Nat.mem_primeFactors.mp hr
  have hv := hp.factorization_pos_of_dvd hn0 hd
  have hl := Real.log_le_log (by exact_mod_cast hp.pos : (0:ℝ)<r)
    (by exact_mod_cast Nat.le_maxPrimeFac hn0 hp hd : (r:ℝ) ≤ n.maxPrimeFac)
  split
  next hh => rw [hh, Nat.cast_one]; linarith
  next hh =>
    have hc : (2:ℝ) ≤ n.factorization r := by exact_mod_cast (by omega : 2 ≤ n.factorization r)
    have hr0 : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hp.one_le)
    simpa using mul_le_mul_of_nonneg_right hc hr0

theorem log_ratio_limit {ι : Type*} {l : Filter ι} {x y : ι → ℝ}
    (hx : Tendsto x l atTop) (hy : Tendsto y l atTop)
    (h : Tendsto (fun i => x i / y i) l (𝓝 1)) :
    Tendsto (fun i => Real.log (x i) / Real.log (y i)) l (𝓝 1) := by
  have hh := ((h.log one_ne_zero).div_atTop
    (Real.tendsto_log_atTop.comp hy)).add (tendsto_const_nhds (x := (1:ℝ)))
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [hx.eventually (eventually_gt_atTop 0),
    hy.eventually (eventually_gt_atTop 1)] with i a b
  change Real.log (x i / y i) / Real.log (y i) + 1 = _
  rw [Real.log_div a.ne' (by linarith)]
  have := (Real.log_pos b).ne'
  field_simp
  ring

/-- Classical inputs: the two PNT limits and Alaoglu–Erdős, Theorem 7.
The sequence may be any sequence of SA numbers tending to infinity. -/
theorem proposition53
    (pntθ : Tendsto (fun x : ℕ => thetaSA x / x) atTop (𝓝 1))
    (pntπ : Tendsto (fun x : ℕ => primeCount x * Real.log x / x) atTop (𝓝 1))
    {n : ℕ → ℕ} (hs : ∀ i, Superabundant (n i)) (hn : Tendsto n atTop atTop)
    (ae7 : Tendsto (fun i => ((n i).maxPrimeFac:ℝ) / Real.log (n i)) atTop (𝓝 1)) :
    Tendsto (fun i => (unitsSA (n i):ℝ) / primeCount (n i).maxPrimeFac) atTop (𝓝 1) ∧
    Tendsto (fun i => primeCount (n i).maxPrimeFac /
      (Real.log (n i) / Real.log (Real.log (n i)))) atTop (𝓝 1) := by
  let p := fun i => (n i).maxPrimeFac
  have hl : Tendsto (fun i => Real.log (n i)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hp : Tendsto (fun i => (p i:ℝ)) atTop atTop := by
    apply (ae7.pos_mul_atTop zero_lt_one hl).congr'
    filter_upwards [hl.eventually (eventually_gt_atTop 0)] with i hi
    exact div_mul_cancel₀ _ hi.ne'
  have hpn : Tendsto p atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hp.eventually (eventually_ge_atTop (b:ℝ))] with i hi
    exact_mod_cast hi
  have hθ : Tendsto (fun i => thetaSA (p i) / p i) atTop (𝓝 1) := pntθ.comp hpn
  have hπ : Tendsto (fun i => primeCount (p i) * Real.log (p i) / p i) atTop (𝓝 1) :=
    pntπ.comp hpn
  have hlg := log_ratio_limit hp hl ae7
  have hr : Tendsto (fun i => Real.log (n i) / p i) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one] using ae7.inv₀ one_ne_zero
  have hu : Tendsto (fun i => (unitsSA (n i):ℝ) * Real.log (p i) / p i) atTop (𝓝 1) := by
    have hb := (hθ.const_mul 2).sub hr
    norm_num at hb
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hb hπ
    · filter_upwards [hn.eventually (eventually_gt_atTop 1)] with i hi
      rw [←mul_div_assoc, ←sub_div]
      exact div_le_div_of_nonneg_right (unit_bounds (hs i) hi).1 (Nat.cast_nonneg _)
    · filter_upwards [hp.eventually (eventually_gt_atTop 1)] with i hi
      have hi' : 1 < n i := Nat.one_lt_maxPrimeFac_iff.mp (by exact_mod_cast hi : 1 < p i)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (unit_bounds (hs i) hi').2 (Real.log_pos hi).le)
        (Nat.cast_nonneg _)
  constructor
  · have h := hu.div hπ one_ne_zero
    rw [div_one] at h
    apply h.congr'
    filter_upwards [hp.eventually (eventually_gt_atTop 1)] with i hi
    simp only [Pi.div_apply, p, div_div_div_cancel_right₀
      (by linarith : (p i:ℝ) ≠ 0), mul_div_mul_right _ _ (Real.log_pos hi).ne']
  · have h := (hπ.mul ae7).div hlg one_ne_zero
    rw [mul_one,div_one] at h
    apply h.congr'
    filter_upwards [hp.eventually (eventually_gt_atTop 1),
      hl.eventually (eventually_gt_atTop 1)] with i hi hj
    have hp0 : (p i:ℝ) ≠ 0 := by linarith
    have hl0 := (Real.log_pos hi).ne'
    have hn0 := (Real.log_pos hj).ne'
    have hn1 : Real.log (n i) ≠ 0 := by linarith
    change primeCount (p i) * Real.log (p i) / (p i:ℝ) *
      ((p i:ℝ) / Real.log (n i)) / (Real.log (p i) / Real.log (Real.log (n i))) =
      primeCount (p i) / (Real.log (n i) / Real.log (Real.log (n i)))
    field_simp

/-! The prime-power filter expresses a joint limit, not a fixed-q limit. -/
structure PPInput where
  q : ℕ
  a : ℕ
  prime : q.Prime
  pos : 1 ≤ a

def PPInput.val (x : PPInput) := x.q ^ x.a
def ppTop := Filter.comap PPInput.val atTop
def scaleSA (x : PPInput) : ℝ := (powerSum x.q x.a : ℝ) / x.a
def logMaxSA (x : PPInput) := Real.log (M x.val)

theorem scale_pos (x : PPInput) : 0 < scaleSA x :=
  div_pos (Nat.cast_pos.mpr (powerSum_pos x.prime.pos x.pos)) (Nat.cast_pos.mpr x.pos)

theorem scale_grows : Tendsto scaleSA ppTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨k,hk⟩ := exists_nat_gt b
  apply eventually_comap.mpr
  filter_upwards [eventually_ge_atTop (k*(2*k+4))] with m hm x hx
  apply hk.le.trans
  apply (le_div_iff₀ (by exact_mod_cast x.pos : (0:ℝ)<x.a)).mpr
  have hi : k*x.a ≤ x.val := by
    by_cases h : x.a ≤ 2*k+4
    · exact (Nat.mul_le_mul_left k h).trans (hm.trans hx.ge)
    · have hb := (Nat.choose_le_two_pow x.a 2).trans (Nat.pow_le_pow_left x.prime.two_le x.a)
      rw [Nat.choose_two_right] at hb
      apply le_trans _ hb
      apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
      rw [Nat.mul_comm k, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
  exact_mod_cast hi.trans (power_le_powerSum x.pos)

def packPP (d : ℕ) (q : ↥d.primeFactors) : PPInput :=
    ⟨q.1,d.factorization q.1,Nat.prime_of_mem_primeFactors q.2,
      (Nat.prime_of_mem_primeFactors q.2).factorization_pos_of_dvd
        (Nat.mem_primeFactors.mp q.2).2.2 (Nat.dvd_of_mem_primeFactors q.2)⟩

def factorInputs (d : ℕ) : Finset PPInput :=
  d.primeFactors.attach.image (packPP d)

theorem factorInputs_ne {d : ℕ} (hd : 1 < d) : (factorInputs d).Nonempty :=
  (Nat.nonempty_primeFactors.mpr hd).attach.image _

def factorMaximum (g : PPInput → ℝ) (d : ℕ) : ℝ :=
  if h : 1 < d then (factorInputs d).sup' (factorInputs_ne h) g else 0

theorem factorMaximum_log {d : ℕ} (hd : 1 < d) :
    factorMaximum logMaxSA d = Real.log (M d) := by
  rw [factorMaximum, dite_eq_left hd, M_primePower_reduction hasClassicalStructure hd]
  have hpos : ∀ x : PPInput, 0 < (M x.val:ℝ) := by
    intro x
    have hv : 2 ≤ x.val := x.prime.two_le.trans (Nat.le_pow x.pos)
    exact Nat.cast_pos.mpr ((M_isGreatest hv
      (finite_exceptional_general hasClassicalStructure (show x.val ≠ 0 by omega))).1.1.pos)
  apply le_antisymm
  · apply Finset.sup'_le
    intro x hx
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hx
    apply Real.log_le_log (hpos (packPP d q))
    exact Nat.cast_le.mpr (Finset.le_sup (f:=fun r => M (r^valuation d r)) q.2)
  · obtain ⟨q,hq,he⟩ := Finset.exists_mem_eq_sup d.primeFactors
      (Nat.nonempty_primeFactors.mpr hd) (fun r => M (r^valuation d r))
    rw [he]
    have hx : packPP d ⟨q,hq⟩ ∈ factorInputs d := Finset.mem_image_of_mem (packPP d)
      (Finset.mem_attach _ (⟨q,hq⟩ : ↥d.primeFactors))
    exact Finset.le_sup' logMaxSA hx

theorem factorMaximum_grows : Tendsto (factorMaximum scaleSA) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨k,hk⟩ := eventually_atTop.1 (eventually_comap.mp
    (scale_grows.eventually (eventually_ge_atTop b)))
  filter_upwards [eventually_gt_atTop k.factorial, eventually_gt_atTop 1] with d hd h
  have hex : ∃ q ∈ d.primeFactors, k < q^d.factorization q := by
    by_contra! hn
    have hdiv := (dvd_iff_primePower_dvd (by omega : d ≠ 0)
      (Nat.factorial_pos k).ne').mpr (fun q hq =>
        Nat.dvd_factorial (pow_pos (Nat.prime_of_mem_primeFactors hq).pos _) (hn q hq))
    exact hd.not_ge (Nat.le_of_dvd (Nat.factorial_pos k) hdiv)
  obtain ⟨q,hq,hv⟩ := hex
  have hx : packPP d ⟨q,hq⟩ ∈ factorInputs d :=
    mem_image_of_mem (packPP d) (mem_attach _ _)
  rw [factorMaximum,dite_eq_left h]
  exact (hk _ hv.le (packPP d ⟨q,hq⟩) rfl).trans (le_sup' scaleSA hx)

theorem smallInputs_finite (k : ℕ) : {x : PPInput | x.val ≤ k}.Finite := by
  let g := fun x : PPInput => (x.q,x.a)
  have hi : Function.Injective g := by
    rintro ⟨q,a,hq,ha⟩ ⟨r,b,hr,hb⟩ h
    simp only [g,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  apply ((Set.finite_Iic (k,k)).preimage hi.injOn).subset
  intro x hx
  have hh : x.val ≤ k := hx
  exact ⟨(Nat.le_pow x.pos).trans hh,
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left x.prime.two_le _)).trans hh⟩

/-- A uniform multiplicative estimate for the large inputs transfers through
a finite maximum; the bounded inputs cannot affect the limit. -/
theorem maxTransfer (g : PPInput → ℝ)
    (hlim : Tendsto (fun x => g x / scaleSA x) ppTop (𝓝 1)) :
    Tendsto (fun d => factorMaximum g d / factorMaximum scaleSA d) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨k,hk⟩ := eventually_atTop.1 (eventually_comap.mp
      (hlim.eventually (lt_mem_nhds hb)))
    obtain ⟨B,hB⟩ := ((smallInputs_finite k).image scaleSA).bddAbove
    filter_upwards [factorMaximum_grows.eventually (eventually_gt_atTop B),
      eventually_gt_atTop 1] with d hd h
    rw [factorMaximum,dite_eq_left h] at hd
    obtain ⟨x,hx,he⟩ := exists_mem_eq_sup' (factorInputs_ne h) scaleSA
    rw [he] at hd
    have hbig : k ≤ x.val := le_of_not_gt fun he' =>
      hd.not_ge (hB (Set.mem_image_of_mem _ (show x.val ≤ k from he'.le)))
    rw [factorMaximum,factorMaximum,dite_eq_left h,dite_eq_left h,he]
    exact (hk _ hbig x rfl).trans_le
      (div_le_div_of_nonneg_right (le_sup' g hx) (scale_pos x).le)
  · intro b hb
    obtain ⟨k,hk⟩ := eventually_atTop.1 (eventually_comap.mp
      (hlim.eventually (gt_mem_nhds hb)))
    obtain ⟨B,hB⟩ := ((smallInputs_finite k).image g).bddAbove
    filter_upwards [factorMaximum_grows.eventually (eventually_gt_atTop B),
      eventually_gt_atTop 1] with d hd h
    rw [factorMaximum,dite_eq_left h] at hd
    obtain ⟨x,hx,he⟩ := exists_mem_eq_sup' (factorInputs_ne h) g
    rw [factorMaximum,factorMaximum,dite_eq_left h,dite_eq_left h,he]
    have hs := le_sup' scaleSA hx
    have hp := (scale_pos x).trans_le hs
    apply (div_lt_iff₀ hp).mpr
    by_cases H : k ≤ x.val
    · exact ((div_lt_iff₀ (scale_pos x)).mp (hk _ H x rfl)).trans_le
        (mul_le_mul_of_nonneg_left hs (by linarith))
    · have hu : g x ≤ B := hB (Set.mem_image_of_mem _ (show x.val ≤ k by omega))
      exact (hu.trans_lt hd).trans (by simpa only [one_mul] using mul_lt_mul_of_pos_right hb hp)

theorem corollary52 (primePowerLimit :
    Tendsto (fun x => logMaxSA x / scaleSA x) ppTop (𝓝 1)) :
    Tendsto (fun d : ℕ => Real.log (M d) / factorMaximum scaleSA d) atTop (𝓝 1) := by
  apply (maxTransfer logMaxSA primePowerLimit).congr'
  filter_upwards [eventually_gt_atTop 1] with d hd
  rw [factorMaximum_log hd]

def PPInput.s (x : PPInput) : ℝ := powerSum x.q x.a
def PPInput.e (x : PPInput) := caThreshold x.q x.a
def PPInput.vlog (x : PPInput) := Real.log x.val

theorem PPInput.logs (x : PPInput) : x.vlog = x.a * Real.log (x.q : ℝ) := by
  rw [PPInput.vlog,PPInput.val,Nat.cast_pow,Real.log_pow]

theorem PPInput.vpos (x : PPInput) : 0 < x.vlog :=
  Real.log_pos (by exact_mod_cast x.prime.one_lt.trans_le (Nat.le_pow x.pos))

theorem PPInput.spos (x : PPInput) : 0 < x.s :=
  Nat.cast_pos.mpr (powerSum_pos x.prime.pos x.pos)

theorem PPInput.spread (x : PPInput) :
    (x.val:ℝ) / x.a ≤ scaleSA x ∧ scaleSA x ≤ (x.val:ℝ) := by
  have ha : (0:ℝ)<x.a := Nat.cast_pos.mpr x.pos
  refine ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr (power_le_powerSum x.pos)) ha.le,
    (div_le_iff₀ ha).mpr ?_⟩
  rw [mul_comm]
  suffices powerSum x.q x.a ≤ x.a * x.val by exact_mod_cast this
  calc
    _ ≤ ∑ _j ∈ range x.a, x.val := sum_le_sum fun j hj =>
      Nat.pow_le_pow_right x.prime.pos (show j+1 ≤ x.a from mem_range.mp hj)
    _ = _ := by simp

theorem vlog_grows : Tendsto PPInput.vlog ppTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
    (tendsto_comap : Tendsto PPInput.val ppTop atTop))

theorem logScale_equiv : Tendsto (fun x => Real.log (scaleSA x) / x.vlog) ppTop (𝓝 1) := by
  have ht : Tendsto (fun x : PPInput => Real.log x.vlog / x.vlog) ppTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp vlog_grows
  have hc := (tendsto_const_nhds (x := Real.log (Real.log 2))).div_atTop vlog_grows
  have hl := tendsto_const_nhds (x:=(1:ℝ)) |>.sub (ht.sub hc)
  norm_num at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · apply Eventually.of_forall
    intro x
    have ha : (0:ℝ)<x.a := Nat.cast_pos.mpr x.pos
    have hv : (0:ℝ)<x.val := Nat.cast_pos.mpr (pow_pos x.prime.pos _)
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hq : Real.log 2 ≤ Real.log x.q := Real.log_le_log (by norm_num)
      (by exact_mod_cast x.prime.two_le)
    have hb := Real.log_le_log (mul_pos ha h2)
      ((mul_le_mul_of_nonneg_left hq ha.le).trans x.logs.ge)
    rw [Real.log_mul ha.ne' h2.ne'] at hb
    have h := Real.log_le_log (div_pos hv ha) x.spread.1
    rw [Real.log_div hv.ne' ha.ne'] at h
    change x.vlog - Real.log x.a ≤ _ at h
    rw [←sub_div, ←div_self x.vpos.ne', ←sub_div]
    exact div_le_div_of_nonneg_right (by linarith) x.vpos.le
  · exact Eventually.of_forall fun x =>
      (div_le_one x.vpos).mpr (Real.log_le_log (scale_pos x) x.spread.2)

theorem logScaled (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x => Real.log (c*scaleSA x) / x.vlog) ppTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x:=Real.log c)).div_atTop vlog_grows).add logScale_equiv
  rw [zero_add] at h
  apply h.congr'
  exact Eventually.of_forall fun x => by dsimp; rw [Real.log_mul hc.ne' (scale_pos x).ne',add_div]

theorem logOneInv {α : Type*} {l : Filter α} {f : α → ℝ} (hf : Tendsto f l atTop) :
    Tendsto (fun i => Real.log (1+1/f i) * f i) l (𝓝 1) := by
  have hh := tendsto_const_nhds (x:=(1:ℝ)) |>.add
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hf)
  have h := hh.inv₀ (by norm_num)
  norm_num only [add_zero, inv_one] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [hf.eventually (eventually_gt_atTop 0)] with i hi
    have he : 0 < 1+1/f i := by positivity
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.one_sub_inv_le_log_of_pos he) hi.le)
    exact le_of_eq (by field_simp; ring)
  · filter_upwards [hf.eventually (eventually_gt_atTop 0)] with i hi
    apply le_trans (mul_le_mul_of_nonneg_right
      (Real.log_le_sub_one_of_pos (by positivity : 0 < 1+1/f i)) hi.le)
    rw [add_sub_cancel_left, one_div_mul_cancel hi.ne']

theorem scaledCost (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x => x.e * (c * scaleSA x) * Real.log (c * scaleSA x)) ppTop (𝓝 c) := by
  have hs : Tendsto PPInput.s ppTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop.comp
      (tendsto_comap : Tendsto PPInput.val ppTop atTop))
    exact fun x => Nat.cast_le.mpr (power_le_powerSum x.pos)
  have h := ((logOneInv hs).mul (logScaled c hc)).const_mul c
  rw [mul_one,mul_one] at h
  apply h.congr'
  apply Eventually.of_forall
  intro x
  have ha : (0:ℝ)<x.a := Nat.cast_pos.mpr x.pos
  have hq : 0 < Real.log (x.q:ℝ) := Real.log_pos (by exact_mod_cast x.prime.one_lt)
  dsimp only [PPInput.e,caThreshold,PPInput.s,scaleSA]
  rw [←powerSum_cast_Icc, x.logs]
  field_simp

def leastL (x : PPInput) : ℕ :=
  (exists_smallest_prescribed_ca_witness x.prime x.pos).choose

theorem leastL_spec (x : PPInput) :
    IsSmallestCAMaximizer x.e (leastL x) ∧ (leastL x).factorization x.q = x.a-1 ∧
    leastL x ∈ exceptional x.val :=
  (exists_smallest_prescribed_ca_witness x.prime x.pos).choose_spec

theorem maxSpec (x : PPInput) : M x.val ∈ exceptional x.val ∧ leastL x ≤ M x.val := by
  have hv : 2 ≤ x.val := x.prime.two_le.trans (Nat.le_pow x.pos)
  have hh := M_isGreatest hv (finite_exceptional_general hasClassicalStructure (by omega))
  exact ⟨hh.1, hh.2 (leastL_spec x).2.2⟩

theorem thresholdOne (p : ℕ) : caThreshold p 1 = Real.log (1+1/(p:ℝ))/Real.log p := by
  simp [caThreshold]

theorem leastL_contains (x : PPInput) {r : ℕ} (hr : Nat.Prime r)
    (h : x.e < caThreshold r 1) : r ∣ leastL x := by
  by_contra hnd
  have hn := (leastL_spec x).1.1
  have he := hn.2 (r*leastL x) (Nat.mul_pos hr.pos hn.1)
  change caValue x.e (r*leastL x) ≤ caValue x.e (leastL x) at he
  rw [caValue_mul_of_coprime (hr.coprime_iff_not_dvd.mpr hnd)] at he
  have hle : caLocal x.e r 1 ≤ 1 := by
    rw [←caValue_prime_pow hr, pow_one]
    exact le_of_mul_le_mul_right (by rwa [one_mul]) (caValue_pos hn.1 x.e)
  have hlt := Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hr.one_lt : (1:ℝ)<r) h
  rw [caThreshold_rpow hr le_rfl] at hlt
  have hs := caLocal_step hr x.e 0
  rw [caLocal_zero,one_mul] at hs
  have hp := Real.rpow_pos_of_pos (by exact_mod_cast hr.pos : (0:ℝ)<r) x.e
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hle hp.le)) (by rw [one_mul, hs]; exact hlt)

theorem theta_le_log {N m : ℕ} (hn : 0 < N)
    (hc : ∀ r, Nat.Prime r → r ≤ m → r ∣ N) : thetaSA m ≤ Real.log N := by
  have hd : (∏ r ∈ primesBelow (m+1), r^1) ∣ N := by
    apply prime_product_dvd_of_exponents
    intro r hr
    obtain ⟨hl,hp⟩ := mem_primesBelow.mp hr
    exact hp.factorization_pos_of_dvd hn.ne' (hc r hp (Nat.le_of_lt_succ hl))
  simp only [pow_one] at hd
  have hp : ∀ r ∈ primesBelow (m+1), 0 < (r:ℝ) :=
    fun r hr => Nat.cast_pos.mpr (mem_primesBelow.mp hr).2.pos
  have hl := Nat.cast_le (α:=ℝ) |>.mpr (Nat.le_of_dvd hn hd)
  rw [Nat.cast_prod] at hl
  have h := Real.log_le_log (Finset.prod_pos hp) hl
  rwa [Real.log_prod (fun r hr => (hp r hr).ne')] at h

theorem lowerRange {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∀ᶠ x in ppTop, thetaSA ⌊c * scaleSA x⌋₊ ≤ Real.log (leastL x) := by
  have ht := scale_grows.const_mul_atTop hc
  filter_upwards [(scaledCost c hc).eventually_lt (logOneInv ht) hc1] with x h
  apply theta_le_log (leastL_spec x).1.1.1
  intro r hr hle
  apply leastL_contains x hr
  rw [thresholdOne]
  have hr1 : (1:ℝ) < r := by exact_mod_cast hr.one_lt
  have hr0 : (0:ℝ) < r := by linarith
  have hx := mul_pos hc (scale_pos x)
  have hle' := (Nat.cast_le.mpr hle).trans (Nat.floor_le hx.le)
  apply (lt_div_iff₀ (Real.log_pos hr1)).mpr
  have he : 0 < x.e := caThreshold_pos x.prime x.pos
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.log_le_log hr0 hle') he.le)
  apply lt_of_lt_of_le _ (Real.log_le_log (by positivity : 0 < 1 + 1/(c*scaleSA x))
    (add_le_add_right (one_div_le_one_div_of_le hr0 hle') _))
  exact lt_of_mul_lt_mul_right (by rw [mul_right_comm]; exact h) hx.le

def thetaPNT : Prop := Tendsto (fun x : ℕ => thetaSA x / x) atTop (𝓝 1)

theorem lowerEstimate (pnt : thetaPNT) (b : ℝ) (hb : b < 1) :
    ∀ᶠ x in ppTop, b < Real.log (leastL x) / scaleSA x := by
  obtain ⟨c,hbc,hc1⟩ := exists_between (max_lt hb zero_lt_one)
  have hc := (max_lt_iff.mp hbc).2
  have hsc := scale_grows.const_mul_atTop hc
  let m := fun x => ⌊c * scaleSA x⌋₊
  have htop : Tendsto m ppTop atTop := tendsto_nat_floor_atTop.comp hsc
  have hfloor : Tendsto (fun x => (m x:ℝ) / scaleSA x) ppTop (𝓝 c) := by
    have h := tendsto_const_nhds (x := c) |>.sub
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop scale_grows)
    rw [sub_zero] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    · apply Eventually.of_forall
      intro x
      apply (le_div_iff₀ (scale_pos x)).mpr
      rw [sub_mul,div_mul_cancel₀ _ (scale_pos x).ne']
      exact sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
    · exact Eventually.of_forall fun x =>
        (div_le_iff₀ (scale_pos x)).mpr (Nat.floor_le (mul_pos hc (scale_pos x)).le)
  have h := (Tendsto.comp pnt htop).mul hfloor
  rw [one_mul] at h
  filter_upwards [h.eventually (lt_mem_nhds (max_lt_iff.mp hbc).1), lowerRange hc hc1,
    htop.eventually (eventually_gt_atTop 0)] with x hx hl hm
  change b < thetaSA (m x) / (m x:ℝ) * ((m x:ℝ) / scaleSA x) at hx
  rw [←mul_div_assoc,div_mul_cancel₀ _ (Nat.cast_pos.mpr hm).ne'] at hx
  exact hx.trans_le (div_le_div_of_nonneg_right hl (scale_pos x).le)

theorem logM_grows (pnt : thetaPNT) : Tendsto logMaxSA ppTop atTop := by
  apply tendsto_atTop_mono' ppTop _ (scale_grows.const_mul_atTop (by norm_num : (0:ℝ)<1/2))
  filter_upwards [lowerEstimate pnt (1/2) (by norm_num)] with x hx
  exact ((lt_div_iff₀ (scale_pos x)).mp hx).le.trans
    (Real.log_le_log (Nat.cast_pos.mpr (leastL_spec x).1.1.1) (Nat.cast_le.mpr (maxSpec x).2))

def pMax (x : PPInput) := (M x.val).maxPrimeFac

/-- Theorem 7 from Alaoglu and Erdős, in a uniform tail formulation. -/
def AEseven : Prop := ∀ b : ℝ, 1 < b → ∃ N : ℕ, ∀ n : ℕ, Superabundant n → N ≤ n →
    Real.log n ≤ b * (n.maxPrimeFac : ℝ)

/-- Upper half of the exponent estimate on p. 453, expressed with an
arbitrary multiplicative slack, uniform in the prime divisor q. -/
def AEexponents : Prop := ∀ b : ℝ, 1 < b → ∃ N : ℕ, ∀ n q : ℕ,
    Superabundant n → N ≤ n → q.Prime → q ∣ n →
    caThreshold q (n.factorization q + 1) ≤ b * caThreshold n.maxPrimeFac 1

theorem max_grows (pnt : thetaPNT) : Tendsto (fun x => M x.val) ppTop atTop := by
  apply tendsto_natCast_atTop_iff (R:=ℝ) |>.mp
  apply tendsto_atTop_mono _ (logM_grows pnt)
  intro x
  have h := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (maxSpec x).1.1.pos : (0:ℝ)<M x.val)
  exact h.trans (sub_le_self _ zero_le_one)

theorem threshold_anti {q i j : ℕ} (hq : q.Prime) (hi : 1 ≤ i) (hij : i ≤ j) :
    caThreshold q j ≤ caThreshold q i := by
  unfold caThreshold
  rw [←powerSum_cast_Icc,←powerSum_cast_Icc]
  have hp : (0:ℝ) < powerSum q i := Nat.cast_pos.mpr (powerSum_pos hq.pos hi)
  have hle : (powerSum q i:ℝ) ≤ powerSum q j := Nat.cast_le.mpr (powerSum_mono_index q hij)
  have hj := hp.trans_le hle
  exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
    (add_le_add_right (one_div_le_one_div_of_le hp hle) 1)) (Real.log_natCast_nonneg _)

theorem upperPrime (pnt : thetaPNT) (ae : AEexponents) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ x in ppTop, (pMax x:ℝ) ≤ c * scaleSA x := by
  obtain ⟨b,hb,hbc⟩ := exists_between hc
  obtain ⟨N,hN⟩ := ae b hb
  have hc0 : 0 < c := by linarith
  filter_upwards [(max_grows pnt).eventually (eventually_ge_atTop N),
    (scaledCost c hc0).eventually (lt_mem_nhds hbc),
    (scale_grows.const_mul_atTop hc0).eventually (eventually_gt_atTop 1)] with x hx ht hs
  have hn := (maxSpec x).1
  by_cases hq : x.q ∣ M x.val
  · have hle : (M x.val).factorization x.q < x.a := by
      exact lt_of_not_ge (fun h => hn.2
        ((x.prime.pow_dvd_iff_le_factorization hn.1.pos.ne').mpr h))
    have he : x.e ≤ b * caThreshold (pMax x) 1 :=
      (threshold_anti x.prime (Nat.succ_pos _) hle).trans (hN _ _ hn.1 hx x.prime hq)
    rw [thresholdOne, ←mul_div_assoc] at he
    by_contra! hh
    have hp := hs.trans hh
    have hp0 : (0:ℝ)<pMax x := by linarith
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+1/(pMax x:ℝ))
    rw [add_sub_cancel_left] at hlog
    have h1 := (le_div_iff₀ (Real.log_pos hp)).mp he
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hlog (by linarith))
    rw [←mul_div_assoc, mul_one] at h2
    have h3 := (le_div_iff₀ hp0).mp h2
    have hep : 0 < x.e := caThreshold_pos x.prime x.pos
    have h4 := mul_le_mul
      (mul_le_mul_of_nonneg_left hh.le hep.le)
      (Real.log_le_log (by linarith : 0 < c*scaleSA x) hh.le)
      (Real.log_pos hs).le (mul_pos hep hp0).le
    rw [mul_right_comm x.e] at h3
    exact ht.not_ge (h4.trans h3)
  · have hcut : pMax x < x.q := by
      by_cases h : 1 < M x.val
      · exact lt_of_not_ge fun H => hq (hn.1.no_gap
          (Nat.prime_maxPrimeFac_of_one_lt h) x.prime Nat.maxPrimeFac_dvd H)
      · exact lt_of_le_of_lt (Nat.maxPrimeFac_le.trans (le_of_not_gt h)) x.prime.one_lt
    have hs' : (x.q:ℝ) ≤ scaleSA x := by
      apply (le_div_iff₀ (Nat.cast_pos.mpr x.pos : (0:ℝ)<x.a)).mpr
      rw [mul_comm]
      suffices x.a*x.q ≤ powerSum x.q x.a by exact_mod_cast this
      calc
        _ = ∑ _j ∈ range x.a, x.q := by simp
        _ ≤ _ := sum_le_sum fun j _ => Nat.le_pow (Nat.succ_pos j)
    exact (Nat.cast_le.mpr hcut.le).trans (hs'.trans (le_mul_of_one_le_left (scale_pos x).le hc.le))

/-- Theorem 5.1: both logarithms are equivalent to the same scale. -/
theorem theorem51 (pnt : thetaPNT) (ae7 : AEseven) (ae : AEexponents) :
    Tendsto (fun x => Real.log (leastL x) / scaleSA x) ppTop (𝓝 1) ∧
    Tendsto (fun x => logMaxSA x / scaleSA x) ppTop (𝓝 1) := by
  have leLM : ∀ x, Real.log (leastL x) / scaleSA x ≤ logMaxSA x / scaleSA x := by
    intro x
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr (leastL_spec x).1.1.1)
        (Nat.cast_le.mpr (maxSpec x).2)) (scale_pos x).le
  have hu : ∀ b : ℝ, 1 < b → ∀ᶠ x in ppTop, logMaxSA x / scaleSA x < b := by
    intro b hb
    obtain ⟨c,hc,hcb⟩ := exists_between hb
    have hc0 : 0 < c := by linarith
    obtain ⟨a,ha,hab⟩ := exists_between ((one_lt_div hc0).mpr hcb)
    obtain ⟨N,hN⟩ := ae7 a ha
    filter_upwards [upperPrime pnt ae hc,
      (max_grows pnt).eventually (eventually_ge_atTop N)] with x hx h
    apply (div_lt_iff₀ (scale_pos x)).mpr
    calc
      logMaxSA x ≤ a * (pMax x:ℝ) := hN _ (maxSpec x).1.1 h
      _ ≤ a * (c * scaleSA x) := mul_le_mul_of_nonneg_left hx (by linarith)
      _ < b * scaleSA x := by
        rw [←mul_assoc]
        exact mul_lt_mul_of_pos_right ((lt_div_iff₀ hc0).mp hab) (scale_pos x)
  refine ⟨tendsto_order.mpr ⟨lowerEstimate pnt, ?_⟩, tendsto_order.mpr ⟨?_,hu⟩⟩
  · intro b hb
    filter_upwards [hu b hb] with x hx using (leLM x).trans_lt hx
  · intro b hb
    filter_upwards [lowerEstimate pnt b hb] with x hx using hx.trans_le (leLM x)

theorem sectionFive_general (pnt : thetaPNT) (ae7 : AEseven) (ae : AEexponents) :
    Tendsto (fun d : ℕ => Real.log (M d) / factorMaximum scaleSA d) atTop (𝓝 1) :=
  corollary52 (theorem51 pnt ae7 ae).2

/-- Nonvacuity of the joint prime-power limit. -/
theorem ppTop_nontrivial : ppTop.NeBot := by
  let f := fun i : ℕ => PPInput.mk 2 (i+1) Nat.prime_two (Nat.succ_pos i)
  have hf : Tendsto f atTop ppTop := by
    apply tendsto_comap_iff.mpr
    apply tendsto_atTop_mono _ tendsto_id
    intro i
    change i ≤ 2^(i+1)
    exact le_trans (Nat.le_succ _) Nat.lt_two_pow_self.le
  exact hf.neBot

theorem logarithms_equivalent (pnt : thetaPNT) (ae7 : AEseven) (ae : AEexponents) :
    Tendsto (fun x => Real.log (leastL x) / Real.log (M x.val)) ppTop (𝓝 1) := by
  obtain ⟨hl,hm⟩ := theorem51 pnt ae7 ae
  have h := hl.div hm one_ne_zero
  rw [div_one] at h
  apply h.congr'
  exact Eventually.of_forall fun x => div_div_div_cancel_right₀ (scale_pos x).ne' _ _

end
end SuperabundantBounds
