import SuperabundantBounds.PNTBridge
open Filter Finset
open scoped Topology
namespace SuperabundantBounds
set_option maxHeartbeats 800000
theorem Superabundant.pair_cost {n p q r : ℕ} (hn : Superabundant n) (hp : p.Prime) (hr : r.Prime) (hp2 : r<p) (hq : q.Prime) (hqn : ¬q∣n) (h2n : r∣n) (hpn : p∣n) (hqlt : q<r*p) : 1+1/(q:ℚ)<primeGain r (n.factorization r-1)*primeGain p (n.factorization p-1) := by
  have hpne : p≠r := by omega
  have hcop : Nat.Coprime r p := (Nat.coprime_primes hr hp).2 (by omega)
  have hdvd : r*p∣n := hcop.mul_dvd_of_dvd_of_dvd h2n hpn
  let t := n/(r*p)
  have ht : 0<t := Nat.div_pos (Nat.le_of_dvd hn.pos hdvd) (Nat.mul_pos hr.pos hp.pos)
  have hte : t*(r*p)=n := Nat.div_mul_cancel hdvd
  have hqfac : t.factorization q=0 := Nat.factorization_eq_zero_of_not_dvd (fun h => hqn (dvd_trans h (Nat.div_dvd_of_dvd hdvd)))
  have htf2 : t.factorization r=n.factorization r-1 := by
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, Nat.factorization_mul hr.ne_zero hp.ne_zero]
    simp [hr.factorization, hp.factorization, Ne.symm hpne]
  have htfp : t.factorization p=n.factorization p-1 := by
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, Nat.factorization_mul hr.ne_zero hp.ne_zero]
    simp [hr.factorization, hp.factorization, hpne]
  have htfp' : (t*r).factorization p=t.factorization p := by
    rw [Nat.factorization_mul (Nat.ne_of_gt ht) hr.ne_zero, Finsupp.add_apply]
    simp [hr.factorization, hpne]
  have hrec := (superabundant_iff_rat n).1 hn |>.2 (t*q) (Nat.mul_pos ht hq.pos)
    (by calc
      t*q<t*(r*p) := Nat.mul_lt_mul_of_pos_left hqlt ht
      _=n := hte)
  have hnab : abundancy n=(abundancy t*primeGain r (t.factorization r))*primeGain p (t.factorization p) := by
    conv_lhs => rw [←hte, ←mul_assoc]
    rw [abundancy_mul_prime (Nat.mul_pos ht hr.pos) hp, abundancy_mul_prime ht hr, htfp']
  rw [hnab, abundancy_mul_prime ht hq, hqfac] at hrec
  have hqgain : primeGain q 0=1+1/(q:ℚ) := by simp [primeGain, powerSum]
  rw [hqgain, mul_assoc] at hrec
  have hh := (mul_lt_mul_iff_of_pos_left (abundancy_pos ht)).1 hrec
  simpa [htf2, htfp] using hh

theorem repeated_small {n p r : ℕ} (hn : Superabundant n) (h : PrimeStructure n p)
    (hr : r.Prime) (hd : r ∣ n) (hk : 2 ≤ n.factorization r) : r ≤ Nat.sqrt (100*p) := by
  rw [Nat.le_sqrt']
  by_contra! hbad
  have hp := h.prime.two_le
  have hrp := h.largest r hr hd
  have hrl : 10 < r := by nlinarith
  obtain ⟨s,hs,hs1,hs2⟩ := Nat.exists_prime_lt_and_le_two_mul (r/3) (by omega)
  have hsr : s < r := by omega
  have hss : 10*p < s^2 := by nlinarith [Nat.pow_le_pow_left (show r ≤ 3*s by omega) 2]
  have hsd := hn.no_gap hr hs hd hsr.le
  have hsk := hk.trans (hn.ordered hs hr hsr hd)
  obtain ⟨q,hq,hqp,hq2⟩ := Nat.exists_prime_lt_and_le_two_mul p h.prime.ne_zero
  have hc := hn.pair_cost hr hs hsr hq (fun hd' => hqp.not_ge (h.largest q hq hd'))
    hsd hd (by nlinarith)
  have hb : ∀ t : ℕ, t.Prime → s ≤ t → 2 ≤ n.factorization t →
      primeGain t (n.factorization t-1) ≤ 1+1/((10:ℕ)*p:ℚ) := by
    intro t ht hst hkt
    have hx := primeGain_bound_of_powerSum (k:=n.factorization t-1) ht.pos
      (show 0<10*p by omega)
      (hss.le.trans ((Nat.pow_le_pow_left hst 2).trans
        ((Nat.pow_le_pow_right ht.pos (show 2 ≤ n.factorization t-1+1 by omega)).trans
          (power_le_powerSum (Nat.succ_pos _)))))
    push_cast at hx
    exact hx
  have hu := hc.trans_le (mul_le_mul (hb s hs le_rfl hsk) (hb r hr hsr.le hk)
    (primeGain_pos hr.pos _).le (by positivity))
  push_cast at hu
  have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
  have hq' : (q:ℚ) ≤ 2*p := by exact_mod_cast hq2
  have hq0 : (0:ℚ)<q := by exact_mod_cast hq.pos
  have hp0 : (0:ℚ)<p := by linarith
  field_simp at hu
  nlinarith [mul_le_mul_of_nonneg_right hq' hp0.le]

theorem actualStructure {n : ℕ} (hn : Superabundant n) (hh : 1<n) :
    PrimeStructure n n.maxPrimeFac := by
  obtain ⟨p,h⟩ := hasClassicalStructure n hn (by omega)
  have he := le_antisymm (Nat.le_maxPrimeFac hn.pos.ne' h.prime h.divides)
    (h.largest _ (Nat.prime_maxPrimeFac_of_one_lt hh) Nat.maxPrimeFac_dvd)
  rwa [←he]

theorem logExcess {n : ℕ} (hn : Superabundant n) (hh : 36<n) :
    Real.log n ≤ thetaSA n.maxPrimeFac +
      30 * Real.sqrt n.maxPrimeFac * Real.log n.maxPrimeFac := by
  let p := n.maxPrimeFac
  have h := actualStructure hn (by omega)
  let R := n.primeFactors.filter fun r => 2 ≤ n.factorization r
  have hsub : R ⊆ Icc 1 (Nat.sqrt (100*p)) := by
    intro r hr
    obtain ⟨hm,hk⟩ := mem_filter.mp hr
    have hp := Nat.prime_of_mem_primeFactors hm
    exact mem_Icc.mpr ⟨hp.pos, repeated_small hn h hp (Nat.dvd_of_mem_primeFactors hm) hk⟩
  have hcard : (R.card:ℝ) ≤ 10 * Real.sqrt p := by
    have ht := card_le_card hsub
    simp only [Nat.card_Icc,Nat.add_sub_cancel] at ht
    have hv : (R.card:ℝ)^2 ≤ 100*p := by
      exact_mod_cast (Nat.pow_le_pow_left ht 2).trans (Nat.sqrt_le' _)
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg p : (0:ℝ) ≤ p), Real.sqrt_nonneg (p:ℝ)]
  have hl := Real.log_natCast_nonneg p
  have hsum : ∑ r ∈ R, 3 * Real.log p ≤ 30 * Real.sqrt p * Real.log p := by
    rw [sum_const,nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right hcard hl]
  rw [log_factor_sum hn.pos, thetaSA,←saSupport hn (by omega)]
  apply le_trans _ (add_le_add_right hsum _)
  unfold R
  rw [sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro r hr
  obtain ⟨hp,hd,hn0⟩ := Nat.mem_primeFactors.mp hr
  split
  next hk =>
    have hrp : r < p := by
      apply lt_of_le_of_ne (h.largest _ hp hd)
      intro he
      have ht : n.factorization p = 1 := h.terminal (by omega) (by omega)
      rw [he,ht] at hk
      omega
    have hc := h.factor_pow_lt_cube (by omega) (by omega) hp hd hrp
    have hlog := Real.log_le_log
      (Nat.cast_pos.mpr (pow_pos hp.pos (n.factorization r)) : (0:ℝ)<↑(r^n.factorization r))
      (Nat.cast_le.mpr hc.le)
    simp only [Nat.cast_pow,Real.log_pow, Nat.cast_ofNat] at hlog
    exact hlog.trans (le_add_of_nonneg_left (Real.log_natCast_nonneg r))
  next hk =>
    have hpos := hp.factorization_pos_of_dvd hn0 hd
    simp [show n.factorization r=1 by omega]

theorem largest_grows (k : ℕ) : ∃ N : ℕ, ∀ n : ℕ, Superabundant n → N ≤ n →
    k ≤ n.maxPrimeFac := by
  obtain ⟨q,hk,hq⟩ := Nat.exists_infinite_primes k
  refine ⟨U q 1+1, fun n hn h => ?_⟩
  have hd : q ∣ n := by
    by_contra hnd
    have hh := exceptional_primePower_upper hasClassicalStructure (q:=q) (a:=1)
      hq le_rfl (show n ∈ exceptional (q^1) by rw [pow_one]; exact ⟨hn,hnd⟩)
    omega
  exact hk.trans (Nat.le_maxPrimeFac hn.pos.ne' hq hd)

noncomputable def upperRatio (p : ℕ) : ℝ := thetaSA p / p + 30 * (Real.log p / Real.sqrt p)

theorem upperRatio_limit : Tendsto upperRatio atTop (𝓝 1) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
  have hh : Tendsto (fun p : ℕ => Real.log p / Real.sqrt p) atTop (𝓝 0) := by
    simp only [Real.sqrt_eq_rpow]
    exact h.comp tendsto_natCast_atTop_atTop
  unfold upperRatio
  simpa only [mul_zero,add_zero] using theta_verified.add (hh.const_mul 30)

theorem logSandwich {n : ℕ} (hn : Superabundant n) (hh : 36<n) :
    thetaSA n.maxPrimeFac / n.maxPrimeFac ≤ Real.log n / (n.maxPrimeFac:ℝ) ∧
    Real.log n / (n.maxPrimeFac:ℝ) ≤ upperRatio n.maxPrimeFac := by
  have h := actualStructure hn (by omega)
  have hp : (0:ℝ) < n.maxPrimeFac := Nat.cast_pos.mpr h.prime.pos
  refine ⟨div_le_div_of_nonneg_right
    (theta_le_log hn.pos (fun _ hr hl => h.no_gap hr hl)) hp.le, ?_⟩
  apply (div_le_iff₀ hp).mpr
  apply (logExcess hn hh).trans
  rw [upperRatio,add_mul,div_mul_cancel₀ _ hp.ne']
  apply le_of_eq
  congr 1
  have hs := Real.sqrt_pos.mpr hp
  field_simp
  rw [Real.sq_sqrt hp.le,mul_comm]

theorem aeSeven_verified : AEseven := by
  intro b hb
  obtain ⟨k,hk⟩ := eventually_atTop.1 (upperRatio_limit.eventually (gt_mem_nhds hb))
  obtain ⟨N,hN⟩ := largest_grows k
  refine ⟨max N 37, fun n hn h => ?_⟩
  have hp := (actualStructure hn (by omega)).prime.pos
  apply (div_le_iff₀ (Nat.cast_pos.mpr hp : (0:ℝ)<n.maxPrimeFac)).mp
  exact (logSandwich hn (by omega)).2.trans (hk _ (hN n hn (by omega))).le

theorem largest_equivalent {n : ℕ → ℕ} (hs : ∀ i, Superabundant (n i))
    (hn : Tendsto n atTop atTop) :
    Tendsto (fun i => ((n i).maxPrimeFac:ℝ) / Real.log (n i)) atTop (𝓝 1) := by
  have hp : Tendsto (fun i => (n i).maxPrimeFac) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    obtain ⟨N,hN⟩ := largest_grows k
    filter_upwards [hn.eventually (eventually_ge_atTop N)] with i hi using hN _ (hs i) hi
  have h : Tendsto (fun i => Real.log (n i) / ((n i).maxPrimeFac:ℝ)) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (theta_verified.comp hp)
      (upperRatio_limit.comp hp)
    · filter_upwards [hn.eventually (eventually_gt_atTop 36)] with i hi using (logSandwich (hs i) hi).1
    · filter_upwards [hn.eventually (eventually_gt_atTop 36)] with i hi using (logSandwich (hs i) hi).2
  simpa only [inv_div,inv_one] using h.inv₀ one_ne_zero

theorem units_verified {n : ℕ → ℕ} (hs : ∀ i, Superabundant (n i))
    (hn : Tendsto n atTop atTop) :
    Tendsto (fun i => (unitsSA (n i):ℝ) / primeCount (n i).maxPrimeFac) atTop (𝓝 1) ∧
    Tendsto (fun i => primeCount (n i).maxPrimeFac /
      (Real.log (n i) / Real.log (Real.log (n i)))) atTop (𝓝 1) :=
  proposition53 theta_verified pi_verified hs hn (largest_equivalent hs hn)

theorem theorem51_reduced (ae : AEexponents) :
    Tendsto (fun x => Real.log (leastL x) / scaleSA x) ppTop (𝓝 1) ∧
    Tendsto (fun x => logMaxSA x / scaleSA x) ppTop (𝓝 1) :=
  theorem51 theta_verified aeSeven_verified ae

theorem general_reduced (ae : AEexponents) :
    Tendsto (fun d : ℕ => Real.log (M d) / factorMaximum scaleSA d) atTop (𝓝 1) :=
  sectionFive_general theta_verified aeSeven_verified ae

end SuperabundantBounds
