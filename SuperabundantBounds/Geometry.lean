import SuperabundantBounds.Indices
open Filter Real Finset
open scoped Topology
namespace SuperabundantBounds
noncomputable section
set_option maxHeartbeats 2000000

/-- Construct the four intervals for large a.  Only the lower bound on
log p is used: log p ≥ d a log q. -/
theorem make_geometry (x : PPInput) (b N d t : ℝ) (i j : ℕ)
    (ht : 1000 ≤ t) (hn : N ≤ 2*t^2) (hlog : log (2*t^2+8) ≤ t/10)
    (hwide : 2*(2*t^2)^2 ≤ (t/10)^8)
    (ha : t^3 = (x.a:ℝ)) (hi : 20≤ (i:ℝ)) (hij : i ≤ j)
    (hj : (j:ℝ) ≤ 2*t^2) (hilo : t^2/2 ≤ (i:ℝ))
    (hgap : (1/((i:ℝ)-6)-1/((j:ℝ)+12))*t^3 ≤ b)
    (hsep : 1 ≤ (1/(i:ℝ)-1/(j:ℝ))*t^3*d)
    (hd : 1/2 ≤ d) (hd1 : d ≤ 1) (hp : d*x.vlog ≤ log (pMax x)) (hp1 : 1 < pMax x) :
    Nonempty (Geometry x b N) := by
  let p : ℝ := pMax x
  let T := 2*t^2
  let z := 1+1/T
  let L := (((i:ℝ)-6)*p)^((i:ℝ)⁻¹)
  let H := (((i:ℝ)-4)*p)^((i:ℝ)⁻¹)
  let R := (((j:ℝ)+4)*p)^((j:ℝ)⁻¹)
  let S := (((j:ℝ)+8)*p)^((j:ℝ)⁻¹)
  have hip : 0 < i := by exact_mod_cast (by linarith : (0:ℝ)< i)
  have hjp := hip.trans_le hij
  have hij' : (i:ℝ) ≤ j := Nat.cast_le.mpr hij
  have hi0 : (0:ℝ)< i := by linarith
  have hj0 : (0:ℝ)<j := by linarith
  have hi6 : 0 < (i:ℝ)-6 := by linarith
  have hi4 : 0 < (i:ℝ)-4 := by linarith
  have ht0 : 0<t := by linarith
  have ht1 : 1 ≤ T := by unfold T; nlinarith
  have ht2 : 0<T := by linarith
  have hp0 : 0<p := by unfold p; exact_mod_cast (show 0<pMax x by omega)
  have hl : 0<L := by unfold L; positivity
  have hr : 0<R := by unfold R; positivity
  have hs : 0<S := by unfold S; positivity
  have hz : 0<z := by unfold z; positivity
  have hz2 : z≤2 := by unfold z; linarith [one_div_le_one_div_of_le zero_lt_one ht1]
  have hq : (1:ℝ)/2 ≤ log x.q :=
    (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9]).trans
      (log_le_log (by norm_num) (by exact_mod_cast x.prime.two_le))
  have hq0 : (0:ℝ)<x.q := Nat.cast_pos.mpr x.prime.pos
  have hq1 : 0 < log x.q := by linarith
  change d*x.vlog ≤ log p at hp
  rw [x.logs,←ha,mul_left_comm d] at hp
  have hpl : t^3*(1/4) ≤ log p := (mul_le_mul_of_nonneg_left
    (by nlinarith only [hd,hq] : (1:ℝ)/4 ≤ d*log x.q) (by positivity : 0≤t^3)).trans hp
  have hpl' : t/10 * T ≤ log p := by
    unfold T
    linarith [pow_pos ht0 3]
  have hL : log L = log (((i:ℝ)-6)*p)/i := by unfold L; rw [log_rpow (by positivity),div_eq_inv_mul]
  have hR : log R = log (((j:ℝ)+4)*p)/j := by unfold R; rw [log_rpow (by positivity),div_eq_inv_mul]
  have hS : log S = log (((j:ℝ)+8)*p)/j := by unfold S; rw [log_rpow (by positivity),div_eq_inv_mul]
  have ll : log p / i ≤ log L := by
    rw [hL]; exact div_le_div_of_nonneg_right
      (log_le_log hp0 (le_mul_of_one_le_left hp0.le (by linarith))) hi0.le
  have lr : log p / j ≤ log R := by
    rw [hR]; exact div_le_div_of_nonneg_right
      (log_le_log hp0 (le_mul_of_one_le_left hp0.le (by linarith))) hj0.le
  have hlt : t/10 ≤ log L := by
    apply le_trans _ ll
    exact (le_div_iff₀ hi0).mpr ((mul_le_mul_of_nonneg_left (hij'.trans hj) (by positivity)).trans hpl')
  have hrt : t/10 ≤ log R := by
    apply le_trans _ lr
    exact (le_div_iff₀ hj0).mpr ((mul_le_mul_of_nonneg_left hj (by positivity)).trans hpl')
  have hbt : t/10 ≤ log (p/z) := by
    rw [log_div hp0.ne' hz.ne']
    have hT : 2 ≤ T := by unfold T; nlinarith
    linarith only [log_le_sub_one_of_pos hz, ht, hz2, hpl',mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ t/10)]
  have hTlog : log T ≤ t/10 := (log_le_log ht2 (show T ≤ 2*t^2+8 by unfold T; linarith)).trans hlog
  have hbase : (x.q:ℝ) ≤ R := by
    apply (log_le_log_iff hq0 hr).mp
    apply le_trans _ lr
    rw [le_div_iff₀ hj0]
    apply le_trans _ hp
    have hh : (j:ℝ) ≤ t^3*d := by
      linarith [mul_le_mul_of_nonneg_right hd (pow_pos ht0 3).le,
        mul_le_mul_of_nonneg_right ht (sq_nonneg t)]
    rw [←mul_assoc,mul_comm (log x.q)]
    exact mul_le_mul_of_nonneg_right hh hq1.le
  have hsplit : (x.q:ℝ)*S ≤ L := by
    apply (log_le_log_iff (mul_pos hq0 hs) hl).mp
    rw [log_mul hq0.ne' hs.ne',hS,log_mul (by positivity) hp0.ne',add_div]
    have haux : log ((j:ℝ)+8)/j ≤ log ((i:ℝ)-6)/i := by
      have hsep' : (i:ℝ)*j ≤ ((j:ℝ)-i)*t^3*d := by
        field_simp at hsep
        linarith
      rw [div_le_div_iff₀ hj0 hi0]
      have hdiff : log ((j:ℝ)+8)-log ((i:ℝ)-6) ≤ (((j:ℝ)+8)-((i:ℝ)-6))/((i:ℝ)-6) := by
        rw [←log_div (by positivity) hi6.ne',sub_div,div_self hi6.ne']
        exact log_le_sub_one_of_pos (by positivity)
      have hdiff' := (le_div_iff₀ hi6).mp hdiff
      have hlog2 : 2 ≤ log ((i:ℝ)-6) := by
        have hh := log_le_log (by norm_num : (0:ℝ)<2^4) (show (2:ℝ)^4 ≤ i-6 by nlinarith only [ht,hilo])
        rw [log_pow] at hh
        norm_num at hh
        linarith [log_two_gt_d9]
      have hdiff2 : t/4 ≤ (j:ℝ)-i := by
        have hlow := mul_le_mul hilo (hilo.trans hij') (by positivity) hi0.le
        have hh := mul_le_mul_of_nonneg_left (show d≤1 by linarith)
          (show 0≤((j:ℝ)-i)*t^3 by exact mul_nonneg (sub_nonneg.mpr hij') (by positivity))
        apply le_of_mul_le_mul_right _ (pow_pos ht0 3)
        linarith only [hlow,hsep',hh]
      have hd0 : 0 ≤ log ((j:ℝ)+8) - log ((i:ℝ)-6) := sub_nonneg.mpr (log_le_log hi6 (by linarith))
      linarith only [ht,hdiff2,hdiff',mul_le_mul_of_nonneg_right hlog2 (sub_nonneg.mpr hij'),
        mul_nonneg hd0 (show 0≤ (i:ℝ)-18 by linarith)]
    rw [hL,log_mul hi6.ne' hp0.ne',add_div]
    have hu := mul_le_mul_of_nonneg_right hsep hq1.le
    have hv := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr (one_div_le_one_div_of_le hi0 hij'))
    simp only [div_eq_mul_inv] at hu hv haux ⊢
    linarith only [hu,hv,haux]
  refine ⟨⟨i,j,L,H,R,S,T,hi,hij,hj,
    (log_le_log_iff ht2 (div_pos hp0 hz)).mp (hTlog.trans hbt),
    (log_le_log_iff ht2 hl).mp (hTlog.trans hlt),
    (log_le_log_iff ht2 hr).mp (hTlog.trans hrt),hn,
    rpow_inv_natCast_pow (by positivity) hip.ne',rpow_inv_natCast_pow (by positivity) hip.ne',
    rpow_inv_natCast_pow (by positivity) hjp.ne',rpow_inv_natCast_pow (by positivity) hjp.ne',
    by unfold H; positivity,hs,hbase,hsplit,by rwa [←ha],?_⟩⟩
  intro u hu
  apply hwide.trans
  apply pow_le_pow_left₀ (by positivity)
  rcases hu with hu|hu|hu
  · exact hlt.trans (log_le_log hl hu)
  · exact hrt.trans (log_le_log hr hu)
  · exact hbt.trans (log_le_log (div_pos hp0 hz) hu)

end
end SuperabundantBounds
