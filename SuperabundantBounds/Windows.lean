import SuperabundantBounds.Exchange
open Filter Real Finset
open scoped Topology
namespace SuperabundantBounds
noncomputable section
set_option maxHeartbeats 1600000

structure Window where
  lo : ℝ
  hi : ℝ
  m : ℕ
  one : 1 < lo
  le : lo ≤ hi

def Window.supplied (W : Window) :=
  ∃ S : Finset ℕ, S.card = W.m ∧ ∀ p ∈ S, Nat.Prime p ∧ W.lo < p ∧ (p:ℝ) ≤ W.hi

def Window.fee (W : Window) (i : ℕ) := W.m * (1/W.lo^i)
def Window.benefit (W : Window) (i : ℕ) := W.m * ((1-1/W.lo)/W.hi^i)

theorem supply (k : ℕ) :
    ∃ N : ℝ, ∀ W : Window, N ≤ W.lo → (W.m:ℝ) ≤ (log W.lo)^k →
      (1+1/(log W.lo)^k)*W.lo ≤ W.hi → W.supplied := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (short_primes MediumPNT k)
  refine ⟨N,fun W h h' ht => ?_⟩
  obtain ⟨S,hm,hs⟩ := hN _ h W.m h'
  exact ⟨S,hm,fun r hr => ⟨(hs r hr).1,(hs r hr).2.1,(hs r hr).2.2.trans ht⟩⟩

theorem window_gain {W : Window} {r : ℕ} (h : W.lo < r) (h' : (r:ℝ) ≤ W.hi) (i : ℕ) :
    (1-1/W.lo)/W.hi^i ≤ (1-1/(r:ℝ))/(r:ℝ)^i := by
  have h0 := zero_lt_one.trans W.one
  have hr := h0.trans h
  have hn : 0 ≤ 1-1/W.lo := sub_nonneg.mpr ((div_le_iff₀ h0).mpr (by simpa using W.one.le))
  exact (div_le_div_of_nonneg_left hn (pow_pos hr _) (pow_le_pow_left₀ hr.le h' i)).trans
    (div_le_div_of_nonneg_right (sub_le_sub_left (one_div_le_one_div_of_le h0 h.le) _) (by positivity))

theorem window_swap {W V : Window} {A B : Finset ℕ} (hA : A.card=W.m) (hB : B.card=V.m)
    (ha : ∀ r ∈ A, Nat.Prime r ∧ W.lo < r ∧ (r:ℝ) ≤ W.hi)
    (hb : ∀ r ∈ B, Nat.Prime r ∧ V.lo < r ∧ (r:ℝ) ≤ V.hi)
    {i j : ℕ} (h : W.hi^W.m < V.lo^V.m) (u : V.fee j ≤ W.benefit i) :
    (∏ r ∈ A, r) < ∏ r ∈ B, r ∧
    (∑ r ∈ B, 1/(r:ℝ)^j) ≤ ∑ r ∈ A, (1-1/(r:ℝ))/(r:ℝ)^i := by
  have hv := zero_lt_one.trans V.one
  constructor
  · apply (Nat.cast_lt (α:=ℝ)).mp
    rw [Nat.cast_prod,Nat.cast_prod]
    apply lt_of_le_of_lt (prod_le_prod₀ (fun r _ => Nat.cast_nonneg r) (fun r hr => (ha r hr).2.2))
    rw [prod_const,hA]
    apply h.trans_le
    rw [←hB,←prod_const]
    exact prod_le_prod₀ (fun _ _ => hv.le) (fun r hr => (hb r hr).2.1.le)
  · apply le_trans _ (u.trans _)
    · unfold Window.fee
      rw [←hB,←nsmul_eq_mul,←sum_const]
      exact sum_le_sum fun r hr => one_div_le_one_div_of_le (pow_pos hv j)
        (pow_le_pow_left₀ hv.le (hb r hr).2.1.le j)
    · unfold Window.benefit
      rw [←hA,←nsmul_eq_mul,←sum_const]
      exact sum_le_sum fun r hr => window_gain (ha r hr).2.1 (ha r hr).2.2 i

structure Plan (x : PPInput) (b : ℝ) where
  A : Window
  B : Window
  C : Window
  D : Window
  i : ℕ
  j : ℕ
  size1 : A.hi^A.m < B.lo^B.m
  size2 : C.hi^C.m < D.lo^D.m
  price1 : B.fee 1 ≤ A.benefit i
  price2 : D.fee j ≤ C.benefit 1
  left : A.hi ≤ pMax x
  below : B.hi ≤ pMax x
  above : (pMax x:ℝ) ≤ C.lo
  right : D.hi ≤ pMax x
  base : (x.q:ℝ) ≤ D.lo
  sep : x.q*D.hi ≤ A.lo
  gap : (1/A.lo^i - (1-1/D.lo)/D.hi^j) * pMax x * x.a ≤ b

theorem plan_pair {x : PPInput} {b : ℝ} (P : Plan x b)
    (hA : P.A.supplied) (hB : P.B.supplied) (hC : P.C.supplied) (hD : P.D.supplied)
    (hn : 1<M x.val) : hasPair x b := by
  obtain ⟨A,am,ha⟩ := hA
  obtain ⟨B,bm,hb⟩ := hB
  obtain ⟨C,cm,hc⟩ := hC
  obtain ⟨D,dm,hd⟩ := hD
  have hs := (maxSpec x).1.1
  have inside : ∀ r : ℕ, Nat.Prime r → (r:ℝ) ≤ pMax x → r ∣ M x.val :=
    fun r hr h => hs.no_gap (Nat.prime_maxPrimeFac_of_one_lt hn) hr Nat.maxPrimeFac_dvd (Nat.cast_le.mp h)
  obtain ⟨h1,h3⟩ := window_swap am bm ha hb P.size1 P.price1
  obtain ⟨h2,h4⟩ := window_swap cm dm hc hd P.size2 P.price2
  apply pair_by_blocks x A B C D P.i P.j b
    (fun r hr => ⟨(ha r hr).1,inside _ (ha r hr).1 ((ha r hr).2.2.trans P.left)⟩)
    (fun r hr => ⟨(hb r hr).1,inside _ (hb r hr).1 ((hb r hr).2.2.trans P.below)⟩)
    (fun r hr => ⟨(hc r hr).1,fun h => (P.above.trans_lt (hc r hr).2.1).not_ge
      (Nat.cast_le.mpr (Nat.le_maxPrimeFac hs.pos.ne' (hc r hr).1 h))⟩)
    (fun r hr => ⟨(hd r hr).1,inside _ (hd r hr).1 ((hd r hr).2.2.trans P.right)⟩)
    h1 h2 (by simpa using h3) (by simpa using h4)
  intro r hr s hs'
  refine ⟨(Nat.cast_lt.mp (P.base.trans_lt (hd r hr).2.1)).ne,?_,?_⟩
  · have h := ((mul_le_mul_of_nonneg_left (hd r hr).2.2 (Nat.cast_nonneg x.q)).trans P.sep).trans_lt
      (ha s hs').2.1
    exact_mod_cast h
  · apply le_trans _ P.gap
    have hv := zero_lt_one.trans P.A.one
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_sub (one_div_le_one_div_of_le (pow_pos hv P.i)
        (pow_le_pow_left₀ hv.le (ha s hs').2.1.le P.i))
        (window_gain (hd r hr).2.1 (hd r hr).2.2 P.j)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

def Window.ready (k : ℕ) (N : ℝ) (W : Window) : Prop :=
  N ≤ W.lo ∧ (W.m:ℝ) ≤ (log W.lo)^k ∧ (1+1/(log W.lo)^k)*W.lo ≤ W.hi

def WindowInput : Prop :=
  ∀ b : ℝ, 1 < b → ∃ k : ℕ, ∀ N : ℝ, ∀ᶠ x in tailFilter,
    ∃ P : Plan x b, P.A.ready k N ∧ P.B.ready k N ∧ P.C.ready k N ∧ P.D.ready k N

theorem pairs_from_windows (h : WindowInput) : PairInput := by
  intro b hb
  obtain ⟨k,hk⟩ := h b hb
  obtain ⟨N,hN⟩ := supply k
  have ht : tailFilter ≤ ppTop := inf_le_left
  filter_upwards [hk N,((max_grows theta_verified).eventually (eventually_gt_atTop 1)).filter_mono ht]
    with x hx hn
  obtain ⟨P,hA,hB,hC,hD⟩ := hx
  have hs : ∀ W : Window, W.ready k N → W.supplied := fun W hw => hN W hw.1 hw.2.1 hw.2.2
  exact plan_pair P (hs _ hA) (hs _ hB) (hs _ hC) (hs _ hD) hn

/-- Single-block alternative: insert i-1 nearby primes after removing p.
If one of them is already present i times, swap it for q instead. -/
theorem root_bound (x : PPInput) (hn : 1<M x.val) (i : ℕ) (hi : 2≤ i)
    {y : ℝ} (hy : 2≤y) (hiy : (i:ℝ) ≤ y) (hq : (x.q:ℝ)≤y) (he : y^i = x.s+1)
    (A : Finset ℕ) (hm : A.card=i-1)
    (ha : ∀ r ∈ A, Nat.Prime r ∧ y<r ∧ (r:ℝ)^i ≤ 2*y^i) :
    (pMax x:ℝ) * (i-1:ℕ) ≤ 4*(x.s+1) := by
  have hs := (maxSpec x).1
  have hp : Nat.Prime (pMax x) := Nat.prime_maxPrimeFac_of_one_lt hn
  have hp0 : (0:ℝ)<pMax x := Nat.cast_pos.mpr hp.pos
  have hy0 : 0<y := by linarith
  have hb : ∀ r ∈ A, (M x.val).factorization r < i := by
    intro r hr
    obtain ⟨hpr,hr1,_⟩ := ha r hr
    by_contra! h
    have hd := (hpr.dvd_iff_one_le_factorization hs.1.pos.ne').mpr (by omega)
    have ht := exact_exchange hs.1 {x.q} {r} (by simp [x.prime]) (by simp [hpr,hd])
      (by simpa using (Nat.cast_lt.mp (hq.trans_lt hr1)))
    have hg : gain (M x.val) x.q < cost (M x.val) r := by simpa [gain,cost] using ht
    have hh := (gain_lower x hs.1.pos hs.2).trans_lt (hg.trans_le (cost_upper hs.1.pos hpr hd))
    rw [←he] at hh
    exact hh.not_ge (one_div_le_one_div_of_le (pow_pos hy0 _)
      ((pow_le_pow_left₀ hy0.le hr1.le _).trans (pow_le_pow_right₀ (by linarith) h)))
  have hl : ∀ r ∈ A, 1/(4*y^i) ≤ gain (M x.val) r := by
    intro r hr
    obtain ⟨hpr,hr1,hr2⟩ := ha r hr
    apply le_trans _ (gain_power_lower hpr)
    have hr0 := hy0.trans hr1
    have hr3 := (pow_le_pow_right₀ (show 1≤(r:ℝ) by linarith) (hb r hr)).trans hr2
    have ht : 1/(r:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (hy.trans hr1.le)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    change (r:ℝ)^((M x.val).factorization r + 1) ≤ 2*y^i at hr3
    linarith only [hr3,mul_le_mul_of_nonneg_right ht (pow_pos hy0 i).le]
  by_cases ht : (∏ r ∈ A, r) < pMax x
  · have h := exact_exchange hs.1 A {pMax x} (fun r hr => (ha r hr).1)
      (by simp [hp,show pMax x ∣ M x.val from Nat.maxPrimeFac_dvd]) (by simpa using ht)
    rw [sum_singleton] at h
    have hh := (sum_le_sum hl).trans_lt (h.trans_le (cost_upper hs.1.pos hp Nat.maxPrimeFac_dvd))
    have hr : (pMax x:ℝ) ≤ (pMax x:ℝ)^(M x.val).factorization (pMax x) := by
      exact_mod_cast Nat.le_pow (hp.factorization_pos_of_dvd hs.1.pos.ne' Nat.maxPrimeFac_dvd)
    have hu := hh.trans_le (one_div_le_one_div_of_le hp0 hr)
    rw [sum_const,nsmul_eq_mul,hm,←mul_div_assoc,mul_one,div_lt_div_iff₀ (by positivity) hp0,one_mul] at hu
    rw [←he,mul_comm]
    exact hu.le
  · have hh : (pMax x:ℝ)^i ≤ (2*y^i)^(i-1) := by
      apply (pow_le_pow_left₀ hp0.le (Nat.cast_le.mpr (le_of_not_gt ht)) i).trans
      rw [Nat.cast_prod,←prod_pow,←hm,←prod_const]
      exact prod_le_prod₀ (fun _ _ => by positivity) (fun r hr => (ha r hr).2.2)
    have hd : (pMax x:ℝ) ≤ 2*y^(i-1) := by
      apply le_of_pow_le_pow_left₀ (by omega : i≠0) (by positivity)
      rw [mul_pow,←pow_mul,Nat.mul_comm,pow_mul]
      exact hh.trans (by rw [mul_pow]; gcongr; all_goals norm_num)
    rw [←he]
    have hi' : (i-1:ℕ) ≤ y := by
      exact (Nat.cast_le.mpr (Nat.sub_le i 1)).trans hiy
    apply (mul_le_mul hd hi' (Nat.cast_nonneg _) (by positivity)).trans
    rw [mul_assoc,←pow_succ,Nat.sub_add_cancel (by omega)]
    linarith [pow_pos hy0 i]

theorem roots_available (k : ℕ) :
    ∀ᶠ y : ℝ in atTop, ∀ i : ℕ, (i:ℝ) ≤ (log y)^k →
    ∃ A : Finset ℕ, A.card=i-1 ∧
      ∀ r ∈ A, Nat.Prime r ∧ y<r ∧ (r:ℝ)^i ≤ 2*y^i := by
  filter_upwards [small_growth k (by norm_num : (1:ℝ)<2),short_primes MediumPNT (k+1),
    eventually_gt_atTop 0] with y hg hs hy i hi
  obtain ⟨hu,hu',_,ht⟩ := hg i hi
  obtain ⟨A,hm,ha⟩ := hs (i-1) ((Nat.cast_le.mpr (Nat.sub_le i 1)).trans ht)
  refine ⟨A,hm,fun r hr => ⟨(ha r hr).1,(ha r hr).2.1,?_⟩⟩
  apply (pow_le_pow_left₀ (Nat.cast_nonneg r) (ha r hr).2.2 i).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hu' (by positivity)


theorem root_eventual (i : ℕ) (hi : 2 ≤ i) :
    ∀ᶠ x in ppTop, i ≤ x.a → (pMax x:ℝ) * (i-1:ℕ) ≤ 4*(x.s+1) := by
  have hs : Tendsto PPInput.s ppTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop.comp
      (tendsto_comap : Tendsto PPInput.val ppTop atTop))
    exact fun x => Nat.cast_le.mpr (power_le_powerSum x.pos)
  have hi0 : (0:ℝ)< i := by exact_mod_cast (show 0< i by omega)
  let y := fun x : PPInput => (x.s+1)^((i:ℝ)⁻¹)
  have hy : Tendsto y ppTop atTop :=
    (tendsto_rpow_atTop (inv_pos.mpr hi0)).comp (show Tendsto (fun x : PPInput => x.s+1) ppTop atTop from tendsto_atTop_mono (fun x => le_add_of_nonneg_right zero_le_one) hs)
  filter_upwards [hy.eventually (roots_available 1), hy.eventually (eventually_ge_atTop (i:ℝ)),
    (tendsto_log_atTop.comp hy).eventually (eventually_ge_atTop (i:ℝ)),
    (max_grows theta_verified).eventually (eventually_gt_atTop 1)] with x hA hiy hl hn ha
  have hx := x.spos
  have he : (y x)^i=x.s+1 := Real.rpow_inv_natCast_pow (by positivity) (by omega)
  have hq : (x.q:ℝ) ≤ y x := by
    apply le_of_pow_le_pow_left₀ (by omega : i≠0) (hi0.le.trans hiy)
    rw [he]
    have h : (x.q:ℝ)^i ≤ x.s := by
      unfold PPInput.s
      exact_mod_cast (Nat.pow_le_pow_right x.prime.pos ha).trans (power_le_powerSum x.pos)
    linarith
  obtain ⟨A,hm,h⟩ := hA i (by rw [pow_one]; exact hl)
  exact root_bound x hn i hi ((by exact_mod_cast hi : (2:ℝ) ≤ i).trans hiy) hiy hq he A hm h

theorem large_exponent_small :
    Tendsto (fun x : PPInput => logMaxSA x / x.s) (comap PPInput.a atTop) (𝓝 0) := by
  have ht : comap PPInput.a atTop ≤ ppTop := by
    unfold ppTop
    apply map_le_iff_le_comap.mp
    change Tendsto PPInput.val (comap PPInput.a atTop) atTop
    apply tendsto_atTop_mono _ (tendsto_comap : Tendsto PPInput.a _ atTop)
    intro x
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left x.prime.two_le _)
  obtain ⟨N,hN⟩ := aeSeven_verified 2 (by norm_num)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun x => hb.trans_le (div_nonneg (log_natCast_nonneg _) x.spos.le)
  · intro b hb
    obtain ⟨m,hm⟩ := exists_nat_gt (16/b)
    have hpos : 0<m := Nat.cast_pos.mp ((by positivity : (0:ℝ)<16/b).trans hm)
    filter_upwards [(root_eventual (m+1) (by omega)).filter_mono ht,
      (tendsto_comap : Tendsto PPInput.a _ atTop).eventually (eventually_ge_atTop (m+1)),
      ((max_grows theta_verified).eventually (eventually_ge_atTop N)).filter_mono ht] with x hp ha hn
    have h := hp ha
    rw [Nat.add_sub_cancel] at h
    have h1 : (1:ℝ) ≤ x.s := by
      unfold PPInput.s
      exact_mod_cast powerSum_pos x.prime.pos x.pos
    have h2 := mul_le_mul_of_nonneg_right (hN _ (maxSpec x).1.1 hn) (Nat.cast_nonneg m : (0:ℝ)≤m)
    change logMaxSA x * m ≤ 2*(pMax x:ℝ)*m at h2
    apply (div_lt_iff₀ x.spos).mpr
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg m : (0:ℝ)≤m)
    linarith only [h,h1,h2,mul_lt_mul_of_pos_right ((div_lt_iff₀ hb).mp hm) x.spos]


theorem two_limit :
    Tendsto (fun a : ℕ => log (M (2^a)) / (2:ℝ)^a) atTop (𝓝 0) := by
  let f : ℕ → PPInput := fun a => ⟨2,a+1,Nat.prime_two,by omega⟩
  have hf : Tendsto f atTop (comap PPInput.a atTop) := by
    apply tendsto_comap_iff.mpr
    exact tendsto_atTop_mono (fun a => Nat.le_succ a) tendsto_id
  have h := (large_exponent_small.comp hf).mul_const 2
  rw [zero_mul] at h
  rw [←tendsto_add_atTop_iff_nat 1]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · intro a
    exact div_nonneg (log_natCast_nonneg _) (by positivity)
  · intro a
    change logMaxSA (f a) / (2:ℝ)^(a+1) ≤ logMaxSA (f a) / (f a).s * 2
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (f a).spos,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (log_natCast_nonneg _)
    have he := powerSum_two (a+1)
    rw [pow_succ 2 (a+1),mul_comm] at he
    change (powerSum 2 (a+1):ℝ) ≤ _
    exact_mod_cast (by omega : powerSum 2 (a+1) ≤ 2*2^(a+1))

end
end SuperabundantBounds
