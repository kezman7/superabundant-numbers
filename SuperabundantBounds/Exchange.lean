import SuperabundantBounds.Quantitative
open Filter Real Finset
open scoped Topology
namespace SuperabundantBounds
noncomputable section
set_option maxHeartbeats 1400000

def gain (n r : ℕ) := log (primeGain r (n.factorization r) : ℝ)
def cost (n r : ℕ) := log (primeGain r (n.factorization r-1) : ℝ)

theorem exact_exchange {n : ℕ} (hn : Superabundant n) (A B : Finset ℕ)
    (ha : ∀ r ∈ A, Nat.Prime r) (hb : ∀ r ∈ B, Nat.Prime r ∧ r ∣ n)
    (hlt : (∏ r ∈ A, r) < ∏ r ∈ B, r) :
    ∑ r ∈ A, Real.log (primeGain r (n.factorization r) : ℝ) <
      ∑ r ∈ B, Real.log (primeGain r (n.factorization r-1):ℝ) := by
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
  have hB : ∀ r ∈ B, t.factorization r = n.factorization r-1 := by
    intro r hr
    unfold t
    rw [Nat.factorization_div hd,Finsupp.tsub_apply,
      Nat.factorization_prod_apply (fun r hr => (hb r hr).1.ne_zero),sum_eq_single_of_mem r hr]
    · simp [(hb r hr).1.factorization]
    · intro i hi hi'
      simp [(hb i hi).1.factorization,Ne.symm hi']
  have hl : (∏ r ∈ A, primeGain r (n.factorization r)) < ∏ r ∈ B, (primeGain r (n.factorization r-1)) := by
    apply lt_of_le_of_lt _ (h'.trans_eq (prod_congr rfl (fun r hr => by rw [hB r hr])))
    apply prod_le_prod₀ (fun r hr => (primeGain_pos (ha r hr).pos _).le)
    intro r hr
    have hn' : t.factorization r ≤ n.factorization r :=
      ((Nat.factorization_le_iff_dvd ht.ne' hn.pos.ne').mpr (Nat.div_dvd_of_dvd hd)) r
    unfold primeGain
    gcongr
    · exact_mod_cast powerSum_pos (ha r hr).pos (Nat.succ_pos _)
    · exact powerSum_mono_index r (Nat.succ_le_succ hn')
  have hr : (∏ r ∈ A, (primeGain r (n.factorization r):ℝ)) < ∏ r ∈ B, (primeGain r (n.factorization r-1):ℝ) := by
    have hcast : ((∏ r ∈ A, primeGain r (n.factorization r)):ℚ) < ∏ r ∈ B, (primeGain r (n.factorization r-1)) := hl
    have hreal := (Rat.cast_lt (K:=ℝ)).mpr hcast
    push_cast at hreal
    exact hreal
  have hx : ∀ r ∈ A, (0:ℝ)<primeGain r (n.factorization r) :=
    fun r h => by exact_mod_cast primeGain_pos (ha r h).pos (n.factorization r)
  have hy := Real.log_lt_log (prod_pos hx) hr
  rwa [Real.log_prod (fun r h => (hx r h).ne'),Real.log_prod (fun r hr => (show (0:ℝ)<primeGain r (n.factorization r-1) by exact_mod_cast primeGain_pos (hb r hr).1.pos (n.factorization r-1)).ne')] at hy



theorem pair_exchange {n q r s : ℕ} (hn : Superabundant n) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hd : s ∣ n) (hne : q ≠ r) (hlt : q*r < s) :
    gain n q + gain n r < cost n s := by
  have h := exact_exchange hn {q,r} {s}
    (by simp [hq,hr]) (by simp [hs,hd]) (by simpa [hne] using hlt)
  simpa [gain,cost,hne] using h

theorem gain_lower {n : ℕ} (x : PPInput) (hn : 0<n) (hnd : ¬ x.val ∣ n) :
    1/(x.s+1) ≤ gain n x.q := by
  have hx : n.factorization x.q < x.a := lt_of_not_ge fun h =>
    hnd ((x.prime.pow_dvd_iff_le_factorization hn.ne').mpr h)
  have h : (powerSum x.q (n.factorization x.q+1):ℝ) ≤ x.s :=
    Nat.cast_le.mpr (powerSum_mono_index _ hx)
  have hp : (0:ℝ)<powerSum x.q (n.factorization x.q+1) :=
    Nat.cast_pos.mpr (powerSum_pos x.prime.pos (Nat.succ_pos _))
  unfold gain primeGain
  push_cast
  apply (one_div_le_one_div_of_le (by positivity) (add_le_add_left h 1)).trans
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity))
  exact le_of_eq (by field_simp; ring)

def hasPair (x : PPInput) (b : ℝ) : Prop :=
  let n := M x.val
  ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s ∣ n ∧ x.q ≠ r ∧ x.q*r < s ∧
    (cost n s - gain n r) * (pMax x:ℝ) * x.a ≤ b

theorem pair_bound (x : PPInput) {b : ℝ} (h : hasPair x b) :
    (pMax x:ℝ) * x.a ≤ b * (x.s+1) := by
  obtain ⟨r,s,hr,hs,hd,hne,hlt,h⟩ := h
  have hn := (maxSpec x).1
  have hg := pair_exchange hn.1 x.prime hr hs hd hne hlt
  have hu := (gain_lower x hn.1.pos hn.2).trans (le_sub_iff_add_le.mpr hg.le)
  have hv := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu
    (Nat.cast_nonneg (pMax x))) (Nat.cast_nonneg x.a)).trans h
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul] at hv
  exact (div_le_iff₀ (by have := x.spos; positivity)).mp hv

def PairInput : Prop := ∀ b : ℝ, 1<b → ∀ᶠ x in tailFilter, hasPair x b

theorem limits_of_pairs (h : PairInput) :
    Tendsto (fun x => logMaxSA x / scaleSA x) ppTop (𝓝 1) ∧
    Tendsto (fun d : ℕ => log (M d) / factorMaximum scaleSA d) atTop (𝓝 1) := by
  suffices H : Tendsto (fun x => logMaxSA x / scaleSA x) ppTop (𝓝 1) from
    ⟨H,corollary52 H⟩
  apply upper_from_tail
  intro b hb
  obtain ⟨c,hc,hcb⟩ := exists_between hb
  obtain ⟨e,he,hec⟩ := exists_between hc
  have hc0 := zero_lt_one.trans hc
  obtain ⟨a,ha,hab⟩ := exists_between ((one_lt_div hc0).mpr hcb)
  obtain ⟨N,hN⟩ := aeSeven_verified a ha
  have htop : tailFilter ≤ ppTop := inf_le_left
  have hs : Tendsto PPInput.s ppTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop.comp
      (tendsto_comap : Tendsto PPInput.val ppTop atTop))
    exact fun x => Nat.cast_le.mpr (power_le_powerSum x.pos)
  filter_upwards [h e he, ((max_grows theta_verified).eventually (eventually_ge_atTop N)).filter_mono htop,
    (hs.eventually (eventually_gt_atTop (e/(c-e)))).filter_mono htop] with x hx hn hs'
  have hu : (pMax x:ℝ) ≤ c*scaleSA x := by
    change (pMax x:ℝ) ≤ c*(x.s/x.a)
    rw [←mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr x.pos)]
    exact (pair_bound x hx).trans (by linarith [(div_lt_iff₀ (sub_pos.mpr hec)).mp hs'])
  apply (div_lt_iff₀ (scale_pos x)).mpr
  exact ((hN _ (maxSpec x).1.1 hn).trans
    (mul_le_mul_of_nonneg_left hu (by linarith))).trans_lt
    (by rw [←mul_assoc]; exact mul_lt_mul_of_pos_right ((lt_div_iff₀ hc0).mp hab) (scale_pos x))

theorem cost_upper {n r : ℕ} (hn : 0<n) (hr : Nat.Prime r) (hd : r ∣ n) :
    cost n r ≤ 1/((r:ℝ)^n.factorization r) := by
  have hk := hr.factorization_pos_of_dvd hn.ne' hd
  unfold cost primeGain
  rw [Nat.sub_add_cancel hk]
  push_cast
  apply (log_le_sub_one_of_pos (by positivity : (0:ℝ)<1+1/(powerSum r (n.factorization r):ℝ))).trans
  rw [add_sub_cancel_left]
  exact one_div_le_one_div_of_le (pow_pos (Nat.cast_pos.mpr hr.pos) _) (by exact_mod_cast power_le_powerSum hk)

theorem gain_power_lower {n r : ℕ} (hr : r.Prime) :
    (1-1/(r:ℝ))/((r:ℝ)^(n.factorization r+1)) ≤ gain n r := by
  have hr0 : (0:ℝ)<r := Nat.cast_pos.mpr hr.pos
  let k := n.factorization r+1
  have hpos : (0:ℝ)<powerSum r k := Nat.cast_pos.mpr (powerSum_pos hr.pos (Nat.succ_pos _))
  have he : (powerSum r k:ℝ)*((r:ℝ)-1)=(r:ℝ)^(k+1)-r := by
    have hh := congrArg (fun t : ℚ => (t:ℝ)) (powerSum_mul_sub (p:=r) (k:=k))
    push_cast at hh
    exact hh
  change (1-1/(r:ℝ))/((r:ℝ)^k) ≤ log ((1+1/(powerSum r k:ℚ):ℚ):ℝ)
  push_cast
  apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity))
  rw [pow_succ] at he
  field_simp
  nlinarith

/-- A whole interval of low valuations would give a profitable exchange.
The dual statement below detects intervals of high valuations. -/
theorem force_high {n : ℕ} (hn : Superabundant n) (A B : Finset ℕ)
    (ha : ∀ r ∈ A, Nat.Prime r) (hb : ∀ r ∈ B, Nat.Prime r ∧ r ∣ n)
    (hlt : (∏ r ∈ A, r) < ∏ r ∈ B, r)
    (i : ℕ) (bad : (∑ r ∈ B, 1/(r:ℝ)) ≤ ∑ r ∈ A, (1-1/(r:ℝ))/(r:ℝ)^i) :
    ∃ r ∈ A, i ≤ n.factorization r := by
  by_contra! h
  apply (exact_exchange hn A B ha hb hlt).not_ge
  apply le_trans _ (bad.trans _)
  · apply sum_le_sum
    intro r hr
    obtain ⟨hp,hd⟩ := hb r hr
    have hr0 : (0:ℝ)<r := Nat.cast_pos.mpr hp.pos
    exact (cost_upper hn.pos hp hd).trans (one_div_le_one_div_of_le hr0
      (by exact_mod_cast Nat.le_pow (hp.factorization_pos_of_dvd hn.pos.ne' hd)))
  · apply sum_le_sum
    intro r hr
    have hr1 : (1:ℝ)≤r := by exact_mod_cast (ha r hr).one_le
    have hr0 : (0:ℝ)<r := Nat.cast_pos.mpr (ha r hr).pos
    apply le_trans _ (gain_power_lower (ha r hr))
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr ((div_le_iff₀ hr0).mpr (by simpa using hr1)))
      (by positivity) (pow_le_pow_right₀ hr1 (h r hr))

theorem force_low {n : ℕ} (hn : Superabundant n) (A B : Finset ℕ)
    (ha : ∀ r ∈ A, Nat.Prime r ∧ ¬r ∣ n) (hb : ∀ r ∈ B, Nat.Prime r ∧ r ∣ n)
    (hlt : (∏ r ∈ A, r) < ∏ r ∈ B, r)
    (i : ℕ) (bad : (∑ r ∈ B, 1/(r:ℝ)^i) ≤ ∑ r ∈ A, (1-1/(r:ℝ))/(r:ℝ)) :
    ∃ r ∈ B, n.factorization r < i := by
  by_contra! h
  apply (exact_exchange hn A B (fun r hr => (ha r hr).1) hb hlt).not_ge
  apply le_trans _ (bad.trans _)
  · apply sum_le_sum
    intro r hr
    obtain ⟨hp,hd⟩ := hb r hr
    have hr0 : (0:ℝ)<r := Nat.cast_pos.mpr hp.pos
    exact (cost_upper hn.pos hp hd).trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast hp.one_le) (h r hr)))
  · apply sum_le_sum
    intro r hr
    have hg := gain_power_lower (n:=n) (ha r hr).1
    rw [Nat.factorization_eq_zero_of_not_dvd (ha r hr).2,zero_add,pow_one] at hg
    exact hg

theorem pair_by_blocks (x : PPInput) (A B C D : Finset ℕ) (i j : ℕ) (b : ℝ)
    (ha : ∀ s ∈ A, Nat.Prime s ∧ s ∣ M x.val)
    (hb : ∀ p ∈ B, Nat.Prime p ∧ p ∣ M x.val)
    (hc : ∀ p ∈ C, Nat.Prime p ∧ ¬p ∣ M x.val)
    (hd : ∀ r ∈ D, Nat.Prime r ∧ r ∣ M x.val)
    (h1 : (∏ r ∈ A, r) < ∏ r ∈ B, r)
    (h2 : (∏ r ∈ C, r) < ∏ r ∈ D, r)
    (h3 : (∑ r ∈ B, 1/(r:ℝ)) ≤ ∑ r ∈ A, (1-1/(r:ℝ))/(r:ℝ)^i)
    (h4 : (∑ r ∈ D, 1/(r:ℝ)^j) ≤ ∑ r ∈ C, (1-1/(r:ℝ))/(r:ℝ))
    (h5 : ∀ r ∈ D, ∀ s ∈ A, x.q ≠ r ∧ x.q*r < s ∧
      (1/(s:ℝ)^i - (1-1/(r:ℝ))/(r:ℝ)^j) * pMax x * x.a ≤ b) : hasPair x b := by
  have hn := (maxSpec x).1.1
  obtain ⟨s,hs,hks⟩ := force_high hn A B (fun r hr => (ha r hr).1) hb h1 i h3
  obtain ⟨r,hr,hkr⟩ := force_low hn C D hc hd h2 j h4
  obtain ⟨hne,hlt,hu⟩ := h5 r hr s hs
  obtain ⟨hp,hdv⟩ := ha s hs
  have hpr := (hd r hr).1
  have hs0 : (0:ℝ)<s := Nat.cast_pos.mpr hp.pos
  have hr0 : (0:ℝ)<r := Nat.cast_pos.mpr hpr.pos
  have hr1 : (1:ℝ)≤r := by exact_mod_cast hpr.one_le
  refine ⟨r,s,hpr,hp,hdv,hne,hlt,?_⟩
  apply le_trans _ hu
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sub_le_sub
  · exact (cost_upper hn.pos hp hdv).trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast hp.one_le) hks))
  · apply le_trans _ (gain_power_lower hpr)
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr ((div_le_iff₀ hr0).mpr (by simpa using hr1)))
      (by positivity) (pow_le_pow_right₀ hr1 hkr)

end
end SuperabundantBounds
