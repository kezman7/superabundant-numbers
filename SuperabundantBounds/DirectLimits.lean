import SuperabundantBounds.FiniteEnumeration
import SuperabundantBounds.LargestPrime
import SuperabundantBounds.ExactCA
open Filter Finset
open scoped Topology
namespace SuperabundantBounds
noncomputable section
set_option maxHeartbeats 1200000

theorem leastL_limit :
    Tendsto (fun x => Real.log (leastL x) / scaleSA x) ppTop (𝓝 1) := by
  have hg : Tendsto (fun x => leastL x) ppTop atTop := by
    apply tendsto_natCast_atTop_iff (R:=ℝ) |>.mp
    apply tendsto_atTop_mono' ppTop _ (scale_grows.const_mul_atTop (by norm_num : (0:ℝ)<1/2))
    filter_upwards [lowerEstimate theta_verified (1/2) (by norm_num)] with x hx
    have h := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (leastL_spec x).1.1.1 : (0:ℝ)<leastL x)
    exact ((lt_div_iff₀ (scale_pos x)).mp hx).le.trans (h.trans (sub_le_self _ zero_le_one))
  refine tendsto_order.2 ⟨lowerEstimate theta_verified, ?_⟩
  intro b hb
  obtain ⟨c,hc,hcb⟩ := exists_between hb
  have hc0 : 0 < c := by linarith
  obtain ⟨a,ha,hab⟩ := exists_between ((one_lt_div hc0).mpr hcb)
  obtain ⟨N,hN⟩ := aeSeven_verified a ha
  filter_upwards [hg.eventually (eventually_ge_atTop N),hg.eventually (eventually_gt_atTop 1),
    (scaledCost c hc0).eventually (lt_mem_nhds hc),
    (scale_grows.const_mul_atTop hc0).eventually (eventually_gt_atTop 1)] with x hn hn' ht hs
  let p := (leastL x).maxPrimeFac
  have hp : Nat.Prime p := Nat.prime_maxPrimeFac_of_one_lt hn'
  have hsa := (leastL_spec x).2.2.1
  have he := (localBounds x hp).2 (hp.factorization_pos_of_dvd hsa.pos.ne' Nat.maxPrimeFac_dvd)
  have h1 := he.trans (threshold_anti hp le_rfl
    (hp.factorization_pos_of_dvd hsa.pos.ne' Nat.maxPrimeFac_dvd))
  rw [thresholdOne] at h1
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ)<p := by linarith
  have h2 := (le_div_iff₀ (Real.log_pos hp1)).mp h1
  have h3 := h2.trans (Real.log_le_sub_one_of_pos (by positivity))
  rw [add_sub_cancel_left, le_div_iff₀ hp0, mul_right_comm] at h3
  have hu : (p:ℝ) ≤ c * scaleSA x := by
    by_contra! h
    have he0 : 0 < x.e := caThreshold_pos x.prime x.pos
    exact ht.not_ge ((mul_le_mul (mul_le_mul_of_nonneg_left h.le he0.le)
      (Real.log_le_log (by linarith : 0<c*scaleSA x) h.le)
      (Real.log_pos hs).le (mul_pos he0 hp0).le).trans h3)
  apply (div_lt_iff₀ (scale_pos x)).mpr
  exact ((hN _ hsa hn).trans (mul_le_mul_of_nonneg_left hu (by linarith))).trans_lt
    (by rw [←mul_assoc]; exact mul_lt_mul_of_pos_right ((lt_div_iff₀ hc0).mp hab) (scale_pos x))

theorem general_lower {b : ℝ} (hb : b < 1) :
    ∀ᶠ d : ℕ in atTop, b < Real.log (M d) / factorMaximum scaleSA d := by
  have h := maxTransfer (fun x => Real.log (leastL x)) leastL_limit
  filter_upwards [h.eventually (lt_mem_nhds hb), eventually_gt_atTop 1,
    factorMaximum_grows.eventually (eventually_gt_atTop 0)] with d hd hd' ht
  rw [←factorMaximum_log hd']
  apply hd.trans_le
  apply div_le_div_of_nonneg_right _ ht.le
  rw [factorMaximum,factorMaximum,dite_eq_left hd',dite_eq_left hd']
  apply sup'_le
  intro x hx
  exact (Real.log_le_log (Nat.cast_pos.mpr (leastL_spec x).1.1.1)
    (Nat.cast_le.mpr (maxSpec x).2)).trans (le_sup' logMaxSA hx)


theorem blockGain {t : ℕ} (ht : 0 < t) (S : Finset ℕ)
    (hs : ∀ r ∈ S, Nat.Prime r) :
    abundancy (t * ∏ r ∈ S, r) = abundancy t * ∏ r ∈ S, primeGain r (t.factorization r) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have h := hs p (mem_insert_self _ _)
    have hS : ∀ r ∈ S, Nat.Prime r := fun r hr => hs _ (mem_insert_of_mem hr)
    have hpos : 0 < ∏ r ∈ S, r := prod_pos fun r hr => (hS r hr).pos
    have he : (t * ∏ r ∈ S, r).factorization p = t.factorization p := by
      rw [Nat.factorization_mul ht.ne' hpos.ne', Finsupp.add_apply,
        Nat.factorization_prod_apply (fun r hr => (hS r hr).ne_zero), sum_eq_zero, add_zero]
      intro r hr
      have hne : p ≠ r := by rintro rfl; contradiction
      simp [(hS r hr).factorization,hne]
    rw [prod_insert hp,prod_insert hp,mul_comm p,←mul_assoc,
      abundancy_mul_prime (Nat.mul_pos ht hpos) h,he,ih hS]
    ring

theorem exchange {n : ℕ} (hn : Superabundant n) (A B : Finset ℕ)
    (ha : ∀ r ∈ A, Nat.Prime r) (hb : ∀ r ∈ B, Nat.Prime r ∧ r ∣ n)
    (hlt : (∏ r ∈ A, r) < ∏ r ∈ B, r) :
    ∑ r ∈ A, Real.log (primeGain r (n.factorization r) : ℝ) <
      ∑ r ∈ B, Real.log (1+1/(r:ℝ)) := by
  have hd : (∏ r ∈ B, r) ∣ n := by
    simpa using prime_product_dvd_of_exponents (n:=n) B (fun _ => 1)
      (fun r hr => (hb r hr).1.factorization_pos_of_dvd hn.pos.ne' (hb r hr).2)
  let t := n / (∏ r ∈ B, r)
  have ht : 0<t := Nat.div_pos (Nat.le_of_dvd hn.pos hd) (prod_pos fun r hr => (hb r hr).1.pos)
  have he : t*(∏ r ∈ B, r)=n := Nat.div_mul_cancel hd
  have h := (superabundant_iff_rat n).1 hn |>.2 (t*(∏ r ∈ A, r))
    (Nat.mul_pos ht (prod_pos fun r hr => (ha r hr).pos))
    ((Nat.mul_lt_mul_of_pos_left hlt ht).trans_eq he)
  rw [←he,blockGain ht A ha,blockGain ht B (fun r hr => (hb r hr).1)] at h
  have h' := (mul_lt_mul_iff_of_pos_left (abundancy_pos ht)).mp h
  have hl : (∏ r ∈ A, primeGain r (n.factorization r)) < ∏ r ∈ B, (1+1/(r:ℚ)) := by
    apply lt_of_le_of_lt _ (h'.trans_le (prod_le_prod₀
      (fun r hr => (primeGain_pos (hb r hr).1.pos _).le) (fun r hr => primeGain_le (hb r hr).1.pos _)))
    apply prod_le_prod₀ (fun r hr => (primeGain_pos (ha r hr).pos _).le)
    intro r hr
    have hn' : t.factorization r ≤ n.factorization r :=
      ((Nat.factorization_le_iff_dvd ht.ne' hn.pos.ne').mpr (Nat.div_dvd_of_dvd hd)) r
    unfold primeGain
    gcongr
    · exact_mod_cast powerSum_pos (ha r hr).pos (Nat.succ_pos _)
    · exact powerSum_mono_index r (Nat.succ_le_succ hn')
  have hr : (∏ r ∈ A, (primeGain r (n.factorization r):ℝ)) < ∏ r ∈ B, (1+1/(r:ℝ)) := by
    have hcast : ((∏ r ∈ A, primeGain r (n.factorization r)):ℚ) < ∏ r ∈ B, (1+1/(r:ℚ)) := hl
    have hreal := (Rat.cast_lt (K:=ℝ)).mpr hcast
    push_cast at hreal
    exact hreal
  have hx : ∀ r ∈ A, (0:ℝ)<primeGain r (n.factorization r) :=
    fun r h => by exact_mod_cast primeGain_pos (ha r h).pos (n.factorization r)
  have hy := Real.log_lt_log (prod_pos hx) hr
  rwa [Real.log_prod (fun r h => (hx r h).ne'),Real.log_prod (fun r _ => by positivity)] at hy


theorem interval_primes (m : ℕ) {c : ℝ} (hc : 1<c) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ, S.card = m ∧
      ∀ r ∈ S, Nat.Prime r ∧ n < r ∧ (r:ℝ) ≤ c*n := by
  let f (n : ℕ) := ⌊c*(n:ℝ)⌋₊
  have hc0 : 0<c := by linarith
  have hg : Tendsto f atTop atTop := tendsto_nat_floor_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc0)
  have hf : Tendsto (fun n : ℕ => (f n:ℝ)/n) atTop (𝓝 c) := by
    have h := (tendsto_const_nhds (x:=c)).sub
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)))
    rw [sub_zero] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0:ℝ)<n := Nat.cast_pos.mpr hn
      rw [le_div_iff₀ hn',sub_mul,div_mul_cancel₀ _ hn'.ne']
      exact sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (Nat.floor_le (by positivity))
  have h1 := (Tendsto.comp theta_verified hg).mul hf
  rw [one_mul] at h1
  have h2 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (m:ℝ)
  rw [mul_zero] at h2
  have h3 := theta_verified.add (show Tendsto (fun n : ℕ => (m:ℝ)*(Real.log (f n) / n)) atTop (𝓝 0) from by
    have hh := ((h2.comp hg).mul hf)
    rw [zero_mul] at hh
    apply hh.congr'
    filter_upwards [hg.eventually (eventually_gt_atTop 0)] with n hn
    change m * (Real.log (f n) / (f n:ℝ)) * ((f n:ℝ) / n) = _
    rw [mul_assoc,←mul_div_assoc,div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne'])
  rw [add_zero] at h3
  have h4 := h3.eventually_lt h1 hc
  filter_upwards [h4,hg.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with n h hfn hn
  have hle : n ≤ f n := Nat.le_floor (le_mul_of_one_le_left (Nat.cast_nonneg _) hc.le)
  change thetaSA n / n + m * (Real.log (f n) / n) < thetaSA (f n) / (f n:ℝ) * ((f n:ℝ)/n) at h
  rw [←mul_div_assoc,←add_div,←mul_div_assoc,div_mul_cancel₀ _ (Nat.cast_pos.mpr hfn).ne',
    div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)] at h
  let T := (Nat.primesLE (f n)) \ (Nat.primesLE n)
  have hm : m ≤ T.card := by
    by_contra! hbad
    have hb : ∑ r ∈ T, Real.log r ≤ (m:ℝ)*Real.log (f n) := by
      calc
        _ ≤ ∑ _r ∈ T, Real.log (f n) := sum_le_sum fun r hr =>
          Real.log_le_log (Nat.cast_pos.mpr (Nat.mem_primesLE.mp (mem_sdiff.mp hr).1).2.pos)
            (Nat.cast_le.mpr (Nat.mem_primesLE.mp (mem_sdiff.mp hr).1).1)
        _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbad.le) (Real.log_natCast_nonneg _)
    simp only [thetaSA,below_eq] at h
    have he := Finset.sum_sdiff (s₁:=Nat.primesLE n) (s₂:=Nat.primesLE (f n)) (f:=fun r : ℕ => Real.log (r:ℝ)) (Nat.primesLE_mono hle)
    dsimp [T] at hb
    linarith
  obtain ⟨S,hS,hSm⟩ := exists_subset_card_eq hm
  refine ⟨S,hSm,fun r hr => ?_⟩
  obtain ⟨hfi,hni⟩ := mem_sdiff.mp (hS hr)
  obtain ⟨hrf,hp⟩ := Nat.mem_primesLE.mp hfi
  exact ⟨hp,lt_of_not_ge (fun h => hni (Nat.mem_primesLE.mpr ⟨h,hp⟩)),
    (Nat.cast_le.mpr hrf).trans (Nat.floor_le (by positivity))⟩

theorem scale_exchange {n : ℕ} (hn : Superabundant n) (x : PPInput)
    (hnd : ¬ x.val ∣ n) (A B : Finset ℕ) {u v : ℝ} (hu : 1<u) (hv : 0<v)
    (ha : ∀ r ∈ A, Nat.Prime r ∧ x.q < r ∧ (r:ℝ) ≤ u*x.q)
    (hb : ∀ r ∈ B, Nat.Prime r ∧ v < (r:ℝ) ∧ r ≤ n.maxPrimeFac)
    (hn' : 1<n)
    (hsize : (u*x.q)^A.card < v^B.card) :
    A.card * v < B.card * (u^x.a * x.s + 1) := by
  have hu0 : 0<u := by linarith
  have hlt : (∏ r ∈ A, r) < ∏ r ∈ B, r := by
    have h : (∏ r ∈ A, (r:ℝ)) < ∏ r ∈ B, (r:ℝ) := by
      apply lt_of_le_of_lt (prod_le_prod₀ (fun r _ => Nat.cast_nonneg r) (fun r hr => (ha r hr).2.2))
      rw [prod_const]
      exact hsize.trans_le (by simpa using prod_le_prod₀ (s:=B) (f:=fun _ => v) (g:=fun r : ℕ => (r:ℝ)) (fun _ _ => hv.le) (fun r hr => (hb r hr).2.1.le))
    apply (Nat.cast_lt (α:=ℝ)).mp
    rw [Nat.cast_prod, Nat.cast_prod]
    exact h
  have he := exchange hn A B (fun r hr => (ha r hr).1)
    (fun r hr => ⟨(hb r hr).1,hn.no_gap (Nat.prime_maxPrimeFac_of_one_lt hn')
      (hb r hr).1 Nat.maxPrimeFac_dvd (hb r hr).2.2⟩) hlt
  have hx : n.factorization x.q < x.a := lt_of_not_ge fun h =>
    hnd ((x.prime.pow_dvd_iff_le_factorization hn.pos.ne').mpr h)
  have hlow : ∑ _r ∈ A, 1/(u^x.a*x.s+1) ≤ ∑ r ∈ A, Real.log (primeGain r (n.factorization r):ℝ) := by
    apply sum_le_sum
    intro r hr
    obtain ⟨hp,hqr,hru⟩ := ha r hr
    have hk : n.factorization r+1 ≤ x.a := Nat.succ_le_of_lt ((hn.ordered_all x.prime hp hqr).trans_lt hx)
    have hs : (powerSum r (n.factorization r+1):ℝ) ≤ u^x.a*x.s := by
      apply (Nat.cast_le.mpr (powerSum_mono_index r hk)).trans
      simp only [PPInput.s,powerSum,Nat.cast_sum,Nat.cast_pow,mul_sum]
      apply sum_le_sum
      intro j hj
      apply (pow_le_pow_left₀ (Nat.cast_nonneg r) hru (j+1)).trans
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu.le (mem_range.mp hj)) (by positivity)
    have hr0 : (0:ℝ)<powerSum r (n.factorization r+1) :=
      Nat.cast_pos.mpr (powerSum_pos hp.pos (Nat.succ_pos _))
    unfold primeGain
    push_cast
    apply (one_div_le_one_div_of_le (by positivity) (add_le_add_left hs 1)).trans
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity))
    exact le_of_eq (by field_simp; ring)
  have hhigh : ∑ r ∈ B, Real.log (1+1/(r:ℝ)) ≤ ∑ _r ∈ B, 1/v := by
    apply sum_le_sum
    intro r hr
    apply (Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<1+1/(r:ℝ))).trans
    rw [add_sub_cancel_left]
    exact one_div_le_one_div_of_le hv (hb r hr).2.1.le
  have h := hlow.trans_lt (he.trans_le hhigh)
  have hs0 : 0 < x.s := Nat.cast_pos.mpr (powerSum_pos x.prime.pos x.pos)
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,←mul_div_assoc,←mul_div_assoc,
    mul_one,mul_one,div_lt_div_iff₀ (by positivity) hv] at h
  exact h


theorem exchange_size (x : PPInput) {k m : ℕ} (hm : m+1=x.a*k)
    {u d : ℝ} (_hu : 1<u) (hd : 1<d)
    (hq : u^m * (x.a:ℝ)^k < x.q) :
    (u*x.q)^m < (d*scaleSA x)^k := by
  have ha : (0:ℝ)<x.a := Nat.cast_pos.mpr x.pos
  have hx : (0:ℝ)<x.q := Nat.cast_pos.mpr x.prime.pos
  have hs : (x.q:ℝ)^x.a ≤ x.s := by unfold PPInput.s; exact_mod_cast (power_le_powerSum (p:=x.q) x.pos)
  apply lt_of_lt_of_le _ (pow_le_pow_left₀ (div_nonneg (by positivity) ha.le)
    (show (x.q:ℝ)^x.a/x.a ≤ d*scaleSA x from
      (div_le_div_of_nonneg_right hs ha.le).trans (le_mul_of_one_le_left (scale_pos x).le hd.le)) k)
  rw [div_pow,lt_div_iff₀ (pow_pos ha k),←pow_mul,←hm,pow_succ,mul_pow]
  convert mul_lt_mul_of_pos_left hq (pow_pos hx m) using 1
  ring

/-- Exchange ak-1 primes just above q for k prime divisors above d times
the scale. Both cardinalities are fixed before the PNT is applied. -/
theorem fixed_upper (a : ℕ) (ha : 1≤a) {c : ℝ} (hc : 1<c) :
    ∀ᶠ x in ppTop, x.a=a → (pMax x:ℝ) ≤ c*scaleSA x := by
  obtain ⟨d,hd,hdc⟩ := exists_between hc
  have hd0 : 0<d := by linarith
  have hu' : ∀ᶠ u : ℝ in nhdsWithin 1 (Set.Ioi 1), u^a < d ∧ u*d<c ∧ 1<u := by
    have h : Tendsto (fun u : ℝ => u) (nhdsWithin 1 (Set.Ioi 1)) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact (((h.pow a).eventually (gt_mem_nhds (by simpa using hd : (1:ℝ)^a<d))).and
      ((h.mul_const d).eventually (gt_mem_nhds (by simpa using hdc : 1*d<c)))).and
        self_mem_nhdsWithin |>.mono (fun _ h => ⟨h.1.1,h.1.2,h.2⟩)
  obtain ⟨u,hud,huc,hu⟩ := hu'.exists
  have ha0 : (0:ℝ)<a := Nat.cast_pos.mpr ha
  obtain ⟨k,hk⟩ := exists_nat_gt (d/((a:ℝ)*(d-u^a)))
  have hg := (div_lt_iff₀ (mul_pos ha0 (sub_pos.mpr hud))).mp hk
  have hk0 : 0<k := Nat.cast_pos.mp ((div_pos hd0 (mul_pos ha0 (sub_pos.mpr hud))).trans hk)
  let m := a*k-1
  have hm : m+1=a*k := Nat.sub_add_cancel (Nat.mul_pos ha hk0)
  have hm' : (m:ℝ)+1=a*k := by exact_mod_cast hm
  have hgap : 0 < m*d - k*u^a*a := by nlinarith [congrArg (fun z : ℝ => z*d) hm']
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp (interval_primes m hu)
  obtain ⟨R,hR⟩ := exists_nat_gt (u^m*(a:ℝ)^k)
  have htop := tendsto_nat_floor_atTop.comp (scale_grows.const_mul_atTop hd0)
  filter_upwards [(tendsto_comap : Tendsto PPInput.val ppTop atTop).eventually
    (eventually_gt_atTop ((max Q R)^a)),htop.eventually (interval_primes k hu),
    (max_grows theta_verified).eventually (eventually_gt_atTop 1),
    scale_grows.eventually (eventually_gt_atTop ((k:ℝ)/(m*d-k*u^a*a)))] with x hx hB hn hbig hxa
  have hq : max Q R < x.q := by
    by_contra! h
    exact hx.not_ge (by unfold PPInput.val; rw [hxa]; exact Nat.pow_le_pow_left h a)
  obtain ⟨A,hA,hA'⟩ := hQ x.q (by omega)
  obtain ⟨B,hB,hB'⟩ := hB
  by_contra! hp
  have hs := scale_pos x
  have hu0 : 0<u := by linarith
  have hb : ∀ r ∈ B, Nat.Prime r ∧ d*scaleSA x < (r:ℝ) ∧ r ≤ (M x.val).maxPrimeFac := by
    intro r hr
    obtain ⟨hpr,hr1,hr2⟩ := hB' r hr
    refine ⟨hpr,Nat.lt_of_floor_lt hr1,Nat.cast_le (α:=ℝ) |>.mp ?_⟩
    apply hr2.trans
    apply (mul_le_mul_of_nonneg_left (Nat.floor_le (mul_pos hd0 hs).le) hu0.le).trans
    rw [←mul_assoc]
    exact ((mul_lt_mul_of_pos_right huc hs).trans hp).le
  have he := scale_exchange (maxSpec x).1.1 x (maxSpec x).1.2 A B hu
    (mul_pos hd0 hs) hA' hb hn (by
      rw [hA,hB]
      apply exchange_size x (by rwa [hxa]) hu hd
      rw [hxa]
      exact hR.trans_le (Nat.cast_le.mpr (by omega)))
  rw [hA,hB,hxa] at he
  have hv : x.s = scaleSA x * a := by
    unfold scaleSA PPInput.s
    rw [hxa,div_mul_cancel₀ _ ha0.ne']
  rw [hv] at he
  linarith only [he,(div_lt_iff₀ hgap).mp hbig]

theorem bounded_upper (K : ℕ) {b : ℝ} (hb : 1<b) :
    ∀ᶠ x in ppTop, x.a ≤ K → logMaxSA x / scaleSA x < b := by
  induction K with
  | zero =>
    exact Eventually.of_forall fun x h => by have := x.pos; omega
  | succ K ih =>
    obtain ⟨c,hc,hcb⟩ := exists_between hb
    have hc0 : 0 < c := by linarith
    obtain ⟨a,ha,hab⟩ := exists_between ((one_lt_div hc0).mpr hcb)
    obtain ⟨N,hN⟩ := aeSeven_verified a ha
    filter_upwards [ih,fixed_upper (K+1) (by omega) hc,
      (max_grows theta_verified).eventually (eventually_ge_atTop N)] with x hi hx h hK
    rcases eq_or_lt_of_le hK with he|he
    · apply (div_lt_iff₀ (scale_pos x)).mpr
      exact ((hN _ (maxSpec x).1.1 h).trans
        (mul_le_mul_of_nonneg_left (hx he) (by linarith))).trans_lt
        (by rw [←mul_assoc]; exact mul_lt_mul_of_pos_right ((lt_div_iff₀ hc0).mp hab) (scale_pos x))
    · exact hi (by omega)

theorem bounded_limit (K : ℕ) :
    Tendsto (fun x => logMaxSA x / scaleSA x) (ppTop ⊓ Filter.principal {x | x.a ≤ K}) (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    apply Eventually.filter_mono inf_le_left
    filter_upwards [lowerEstimate theta_verified b hb] with x hx
    exact hx.trans_le (div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr (leastL_spec x).1.1.1)
        (Nat.cast_le.mpr (maxSpec x).2)) (scale_pos x).le)
  · intro b hb
    exact eventually_inf_principal.mpr (bounded_upper K hb)

/-- Residual upper bound as the exponent tends to infinity, uniformly
in the prime base. This proposition is not assumed in bounded_limit. -/
def largePowerUpper : Prop :=
  ∀ b : ℝ, 1 < b → ∀ᶠ x in comap PPInput.a atTop, logMaxSA x / scaleSA x < b

theorem joint_of_large (h : largePowerUpper) :
    Tendsto (fun x => logMaxSA x / scaleSA x) ppTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [lowerEstimate theta_verified b hb] with x hx
    exact hx.trans_le (div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr (leastL_spec x).1.1.1)
        (Nat.cast_le.mpr (maxSpec x).2)) (scale_pos x).le)
  · intro b hb
    obtain ⟨K,hK⟩ := eventually_atTop.mp (eventually_comap.mp (h b hb))
    filter_upwards [bounded_upper K hb] with x hx
    rcases le_total x.a K with ha|ha
    · exact hx ha
    · exact hK _ ha x rfl

theorem general_of_large (h : largePowerUpper) :
    Tendsto (fun d : ℕ => Real.log (M d) / factorMaximum scaleSA d) atTop (𝓝 1) :=
  corollary52 (joint_of_large h)

theorem bounded_general (K : ℕ) :
    Tendsto (fun d : ℕ => Real.log (M d) / factorMaximum scaleSA d)
      (atTop ⊓ Filter.principal {d : ℕ | ∀ q, d.factorization q ≤ K}) (𝓝 1) := by
  classical
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact (general_lower hb).filter_mono inf_le_left
  · intro b hb
    apply eventually_inf_principal.mpr
    obtain ⟨k,hk⟩ := eventually_atTop.1 (eventually_comap.mp (bounded_upper K hb))
    obtain ⟨B,hB⟩ := ((smallInputs_finite k).image logMaxSA).bddAbove
    filter_upwards [factorMaximum_grows.eventually (eventually_gt_atTop B),
      eventually_gt_atTop 1] with d hd h hK
    rw [←factorMaximum_log h]
    rw [factorMaximum,dite_eq_left h] at hd
    obtain ⟨x,hx,he⟩ := exists_mem_eq_sup' (factorInputs_ne h) logMaxSA
    rw [factorMaximum,factorMaximum,dite_eq_left h,dite_eq_left h,he]
    have hs := le_sup' scaleSA hx
    have hp := (scale_pos x).trans_le hs
    apply (div_lt_iff₀ hp).mpr
    have ha : x.a ≤ K := by
      obtain ⟨q,_,rfl⟩ := mem_image.mp hx
      exact hK q.val
    by_cases H : k ≤ x.val
    · exact ((div_lt_iff₀ (scale_pos x)).mp (hk _ H x rfl ha)).trans_le
        (mul_le_mul_of_nonneg_left hs (by linarith))
    · have hu : logMaxSA x ≤ B := hB (Set.mem_image_of_mem _ (show x.val ≤ k by omega))
      exact (hu.trans_lt hd).trans (by simpa only [one_mul] using mul_lt_mul_of_pos_right hb hp)

end
end SuperabundantBounds
