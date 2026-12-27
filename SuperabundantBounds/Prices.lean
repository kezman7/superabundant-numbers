import SuperabundantBounds.Windows
open Filter Real Finset
open scoped Topology
namespace SuperabundantBounds
noncomputable section
set_option maxHeartbeats 2000000

/-- A width test allowing very narrow windows. -/
theorem width_test {l h T : ℝ} {t : ℕ} (hl : 1<l) (hh : 0<h) (ht : 0<t)
    (hT : 1≤T) (hc : (t:ℝ) ≤ T) (hg : (1+1/T)*l^t ≤ h^t)
    (hb : 2*T^2 ≤ (log l)^8) :
    (1+1/(log l)^8)*l ≤ h := by
  have hl0 := zero_lt_one.trans hl
  have hT0 := zero_lt_one.trans_le hT
  have hp := log_pos hl
  have H := log_le_sub_one_of_pos (by positivity : 0<1+1/(log l)^8)
  rw [add_sub_cancel_left] at H
  have h1 : (t:ℝ)*log (1+1/(log l)^8) ≤ log (1+1/T) := by
    apply (mul_le_mul_of_nonneg_left H (Nat.cast_nonneg _)).trans
    apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity))
    field_simp
    nlinarith
  have h2 := log_le_log (by positivity) hg
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at h2
  rw [←log_le_log_iff (by positivity) hh, log_mul (by positivity) hl0.ne']
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr ht : (0:ℝ)<t)
  linarith

theorem feeA {t l h p : ℝ} (ht : 20≤t) (hl : t ≤ l) (hp : 0<p) (hh : h = (t-4)*p) :
    1/(p/(1+1/t)) ≤ (t-1)*((1-1/l)/h) := by
  have ht0 : 0<t := by linarith
  have hh0 : 0<h := by rw [hh]; exact mul_pos (by linarith) hp
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (sub_le_sub_left (one_div_le_one_div_of_le ht0 hl) 1)
      hh0.le) (by linarith : 0≤t-1))
  rw [hh]
  have : 0<t-4 := by linarith
  field_simp
  nlinarith

theorem feeD {t p : ℝ} (ht : 20≤t) (hp : t ≤ p) :
    t*(1/((t+4)*p)) ≤ (1-1/p)/((1+1/t)*p) := by
  have ht0 : 0<t := by linarith
  have hp0 := ht0.trans_le hp
  apply le_trans _ (div_le_div_of_nonneg_right
    (sub_le_sub_left (one_div_le_one_div_of_le ht0 hp) 1) (by positivity : 0≤(1+1/t)*p))
  field_simp
  nlinarith

theorem gapD {t p l : ℝ} (ht : 20≤t) (hp : 0<p) (hl : t≤l) :
    1/((t+12)*p) ≤ (1-1/l)/((t+8)*p) := by
  have ht0 : 0<t := by linarith
  apply le_trans _ (div_le_div_of_nonneg_right
    (sub_le_sub_left (one_div_le_one_div_of_le ht0 hl) 1) (by positivity : 0≤(t+8)*p))
  field_simp
  nlinarith


/-- Abstract interval data: the endpoints of A and D are specified by
powers. The intervals B and C straddle the largest prime. -/
structure Geometry (x : PPInput) (b N : ℝ) where
  i : ℕ
  j : ℕ
  L : ℝ
  H : ℝ
  R : ℝ
  S : ℝ
  T : ℝ
  hi : 20 ≤ (i:ℝ)
  hij : i ≤ j
  hj : (j:ℝ) ≤ T
  pn : T ≤ (pMax x:ℝ) / (1+1/T)
  yl : T ≤ L
  yr : T ≤ R
  one : N ≤ T
  la : L^i = (i-6:ℝ)*pMax x
  ha : H^i = (i-4:ℝ)*pMax x
  ld : R^j = (j+4:ℝ)*pMax x
  hd : S^j = (j+8:ℝ)*pMax x
  posH : 0<H
  posS : 0<S
  base : (x.q:ℝ) ≤ R
  sep : x.q*S ≤ L
  gap : (1/((i:ℝ)-6) - 1/((j:ℝ)+12))*x.a ≤ b
  wide : ∀ u : ℝ, L ≤ u ∨ R ≤ u ∨ (pMax x:ℝ)/(1+1/T) ≤ u → 2*T^2 ≤ (log u)^8

theorem geom_ready {x : PPInput} {b N : ℝ} (G : Geometry x b N) :
    ∃ P : Plan x b, P.A.ready 8 N ∧ P.B.ready 8 N ∧ P.C.ready 8 N ∧ P.D.ready 8 N := by
  let p : ℝ := pMax x
  let z := 1+1/G.T
  have hi := G.hi
  have hij : (G.i:ℝ)≤G.j := Nat.cast_le.mpr G.hij
  have hj := G.hj
  have ht : 20 ≤ G.T := by linarith
  have ht0 : 0<G.T := by linarith
  have hz : 1<z := by unfold z; simp; positivity
  have hz0 := zero_lt_one.trans hz
  have hzz : z≤2 := by
    unfold z
    have h := one_div_le_one_div_of_le zero_lt_one (show 1≤G.T by linarith)
    linarith
  have hb : G.T ≤ p/z := G.pn
  have hp : G.T ≤ p := by
    have := (le_div_iff₀ hz0).mp hb
    nlinarith
  have hp0 := ht0.trans_le hp
  have hpz : p/z ≤ p := div_le_self hp0.le hz.le
  have hl := G.yl
  have hr := G.yr
  have hl0 : 1<G.L := by linarith
  have hr0 : 1<G.R := by linarith
  have hb0 : 1<p/z := by linarith
  have hp1 : 1<p := by linarith
  have hi' : 0<G.i := by exact_mod_cast (by linarith : (0:ℝ)<G.i)
  have hj' := hi'.trans_le G.hij
  have ha : G.L≤G.H := by
    apply le_of_pow_le_pow_left₀ hi'.ne' G.posH.le
    rw [G.la,G.ha]
    exact mul_le_mul_of_nonneg_right (by linarith) hp0.le
  have hd : G.R≤G.S := by
    apply le_of_pow_le_pow_left₀ hj'.ne' G.posS.le
    rw [G.ld,G.hd]
    exact mul_le_mul_of_nonneg_right (by linarith) hp0.le
  have hA : G.H^(G.i-1) < p/z := by
    apply (lt_div_iff₀ hz0).mpr
    apply lt_of_mul_lt_mul_right _ G.posH.le
    rw [mul_right_comm,←pow_succ,Nat.sub_add_cancel hi',G.ha]
    have ht' : ((G.i:ℝ)-4)*z < G.H := by
      unfold z
      have h : (G.i:ℝ)/G.T ≤ 1 := (div_le_one ht0).mpr (by linarith)
      rw [mul_add,mul_one,←mul_div_assoc,mul_one]
      linarith [div_nonneg (by norm_num : (0:ℝ)≤4) ht0.le,sub_div (G.i:ℝ) 4 G.T]
    change ((G.i:ℝ)-4)*p*z < p*G.H
    linarith only [mul_lt_mul_of_pos_right ht' hp0]
  have hD : z*p < G.R^G.j := by
    rw [G.ld]
    exact mul_lt_mul_of_pos_right (by linarith) hp0
  have hHp : G.H≤p := by
    have h : 1 ≤ G.i-1 := by have : 2≤G.i := by exact_mod_cast (by linarith : (2:ℝ)≤G.i)
                             omega
    exact (show G.H ≤ G.H^(G.i-1) by simpa using pow_le_pow_right₀ (hl0.le.trans ha) h).trans (hA.le.trans hpz)
  have hSp : G.S≤p := by
    apply le_of_pow_le_pow_left₀ hj'.ne' hp0.le
    rw [G.hd]
    have h : 3 ≤ G.j := by exact_mod_cast (by linarith : (3:ℝ)≤G.j)
    apply le_trans _ (pow_le_pow_right₀ hp1.le h)
    change ((G.j:ℝ)+8)*p ≤ p^3
    nlinarith [mul_le_mul_of_nonneg_right (show (G.j:ℝ)+8≤p^2 by nlinarith) hp0.le]
  let A : Window := ⟨G.L,G.H,G.i-1,hl0,ha⟩
  let B : Window := ⟨p/z,p,1,hb0,hpz⟩
  let C : Window := ⟨p,z*p,1,hp1,le_mul_of_one_le_left hp0.le hz.le⟩
  let D : Window := ⟨G.R,G.S,G.j,hr0,hd⟩
  have pf : B.fee 1 ≤ A.benefit G.i := by
    simp only [Window.fee,Window.benefit,A,B,pow_one,Nat.cast_one,one_mul,Nat.cast_sub hi']
    have hu := feeA hi (hij.trans (hj.trans hl)) hp0 G.ha
    exact le_trans (one_div_le_one_div_of_le (by positivity)
      (div_le_div_of_nonneg_left hp0.le hz0 (add_le_add_right
        (one_div_le_one_div_of_le (by linarith) (hij.trans hj)) 1))) hu
  have pg : D.fee G.j ≤ C.benefit 1 := by
    simp only [Window.fee,Window.benefit,D,C,pow_one,Nat.cast_one,one_mul,G.ld]
    apply (feeD (by linarith : 20≤(G.j:ℝ)) (hj.trans hp)).trans
    apply div_le_div_of_nonneg_left (sub_nonneg.mpr (by rw [div_le_iff₀ hp0]; linarith)) (by positivity)
    exact mul_le_mul_of_nonneg_right (add_le_add_right (one_div_le_one_div_of_le (by linarith) hj) 1) hp0.le
  have gap : (1/G.L^G.i-(1-1/G.R)/G.S^G.j)*p*x.a ≤ b := by
    rw [G.la,G.hd]
    apply le_trans _ G.gap
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have hg := gapD (by linarith : 20≤(G.j:ℝ)) hp0 (hj.trans hr)
    apply le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hg _) hp0.le)
    change (1/(((G.i:ℝ)-6)*p)-1/(((G.j:ℝ)+12)*p))*p ≤ _
    rw [sub_mul,←div_div,div_mul_cancel₀ _ hp0.ne',←div_div,div_mul_cancel₀ _ hp0.ne']
  let P : Plan x b := ⟨A,B,C,D,G.i,G.j,by simpa [A,B] using hA,by simpa [C,D] using hD,
    pf,pg,hHp,le_rfl,le_rfl,hSp,G.base,G.sep,gap⟩
  have ready : ∀ W : Window, G.T ≤ W.lo → (W.m:ℝ) ≤ G.T →
      2*G.T^2 ≤ (log W.lo)^8 → ∀ t : ℕ, 0<t → (t:ℝ)≤G.T →
      z*W.lo^t ≤ W.hi^t → W.ready 8 N := by
    intro W hw hm hw' t ht' hT h
    exact ⟨G.one.trans hw,hm.trans ((show G.T≤2*G.T^2 by nlinarith).trans hw'),
      width_test W.one ((zero_lt_one.trans W.one).trans_le W.le) ht' (by linarith) hT h hw'⟩
  refine ⟨P,ready A hl (by simp [A,Nat.cast_sub hi']; linarith) (G.wide _ (.inl le_rfl)) G.i hi' (hij.trans hj) ?_,
    ready B hb (by simp [B];linarith) (G.wide _ (.inr (.inr le_rfl))) 1 one_pos (by norm_num;linarith) ?_,
    ready C hp (by simp [C];linarith) (G.wide _ (.inr (.inr hpz))) 1 one_pos (by norm_num;linarith) ?_,
    ready D hr hj (G.wide _ (.inr (.inl le_rfl))) G.j hj' hj ?_⟩
  · simp only [A,G.la,G.ha,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hp0.le
    unfold z
    field_simp
    linarith
  · simp only [B,pow_one,mul_div_cancel₀ _ hz0.ne']
    exact le_rfl
  · simp [C]
  · simp only [D,G.ld,G.hd,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hp0.le
    unfold z
    field_simp
    linarith

end
end SuperabundantBounds
