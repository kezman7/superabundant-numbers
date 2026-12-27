module
public import SuperabundantBounds.LowerBounds
public import SuperabundantBounds.PrimeArithmetic
@[expose] public section
namespace SuperabundantBounds
open Finset
set_option maxHeartbeats 0

theorem real_pow_rpow_comm {x : ℝ} (hx : 0≤x) (k : ℕ) (r : ℝ) : (x^k)^r=(x^r)^k := by
  rw [←Real.rpow_natCast_mul hx, mul_comm (k:ℝ), Real.rpow_mul_natCast hx]
noncomputable def caLocal (ε : ℝ) (p k : ℕ) : ℝ := (∑ j ∈ range (k+1), (p:ℝ)^j)/((p:ℝ)^(1+ε))^k
noncomputable def caValue (ε : ℝ) (n : ℕ) : ℝ := (sigma n:ℝ)/(n:ℝ)^(1+ε)
theorem caLocal_zero (ε : ℝ) (p : ℕ) : caLocal ε p 0=1 := by simp [caLocal]
theorem caLocal_pos {p : ℕ} (hp : 0<p) (ε : ℝ) (k : ℕ) : 0<caLocal ε p k := by
  apply div_pos
  · have : (1:ℝ)≤∑ j ∈ range (k+1), (p:ℝ)^j := by
      simpa using (single_le_sum (f := fun j => (p:ℝ)^j) (fun j _ => pow_nonneg (Nat.cast_nonneg p) j) (show 0∈range (k+1) by simp))
    linarith
  · exact pow_pos (Real.rpow_pos_of_pos (by exact_mod_cast hp) _) _

theorem caValue_prime_pow {p : ℕ} (hp : p.Prime) (ε : ℝ) (k : ℕ) : caValue ε (p^k)=caLocal ε p k := by
  unfold caValue caLocal sigma
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  push_cast
  rw [real_pow_rpow_comm (Nat.cast_nonneg p)]

theorem caValue_factorization {n : ℕ} (hn : n≠0) (ε : ℝ) : caValue ε n=∏ p ∈ n.primeFactors, caLocal ε p (n.factorization p) := by
  unfold caValue
  have hs := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn
  simp only [mul_one] at hs
  have hnprod : n=∏ p ∈ n.primeFactors, p^n.factorization p := (Nat.prod_factorization_pow_eq_self hn).symm
  unfold sigma
  rw [hs]
  have heq : (n:ℝ)^(1+ε)=∏ p ∈ n.primeFactors, ((p:ℝ)^(1+ε))^n.factorization p := by
    conv_lhs => rw [hnprod]
    push_cast
    rw [←Real.finsetProd_rpow]
    · apply prod_congr rfl
      intro p _
      exact real_pow_rpow_comm (Nat.cast_nonneg p) _ _
    · intro p _; exact pow_nonneg (Nat.cast_nonneg p) _
  rw [heq]
  push_cast
  rw [←prod_div_distrib]
  rfl

theorem factorization_prime_product (P : Finset ℕ) (e : ℕ → ℕ) (hP : ∀ p ∈ P, p.Prime) (r : ℕ) : (∏ p ∈ P, p^e p).factorization r=if r∈P then e r else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => pow_ne_zero _ (hP p hp).ne_zero)]
  simp only [Nat.factorization_pow]
  by_cases hr : r∈P
  · rw [ite_eq_left hr, sum_eq_single r]
    · simp [(hP r hr).factorization]
    · intro p hp hpr; simp [(hP p hp).factorization, Ne.symm hpr]
    · exact fun h => (h hr).elim
  · rw [ite_eq_right hr]
    apply sum_eq_zero
    intro p hp
    have hpr : p≠r := by rintro rfl; exact hr hp
    simp [(hP p hp).factorization, Ne.symm hpr]

theorem caMaximizer_of_local (ε : ℝ) (P : Finset ℕ) (e : ℕ → ℕ) (hP : ∀ p ∈ P, p.Prime) (hmax : ∀ p ∈ P, ∀ k, caLocal ε p k≤caLocal ε p (e p)) (hout : ∀ p, p.Prime → p∉P → ∀ k, caLocal ε p k≤1) : IsCAMaximizer ε (∏ p ∈ P, p^e p) := by
  let N := ∏ p ∈ P, p^e p
  have hN : N≠0 := prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (hP p hp).ne_zero)
  refine ⟨Nat.pos_of_ne_zero hN, fun m hm => ?_⟩
  change caValue ε m≤caValue ε N
  have expand (n : ℕ) (hn : n≠0) (T : Finset ℕ) (hsub : n.primeFactors⊆T) : caValue ε n=∏ p ∈ T, caLocal ε p (n.factorization p) := by
    rw [caValue_factorization hn]
    apply prod_subset hsub
    intro p _ hp
    have hz : n.factorization p=0 := Finsupp.notMem_support_iff.mp hp
    rw [hz, caLocal_zero]
  let T := m.primeFactors∪P
  have hNP : N.primeFactors⊆P := by
    intro p hp
    have hf := (Nat.mem_primeFactors.mp hp).2.1
    have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hN hf
    change 0<(∏ p ∈ P, p^e p).factorization p at hpos
    rw [factorization_prime_product P e hP p] at hpos
    by_contra hh
    simp [hh] at hpos
  rw [expand m (Nat.ne_of_gt hm) T subset_union_left, expand N hN T (hNP.trans subset_union_right)]
  apply prod_le_prod₀
  · intro p hp
    have hprime : p.Prime := by
      rcases mem_union.mp hp with hp|hp
      · exact Nat.prime_of_mem_primeFactors hp
      · exact hP p hp
    exact (caLocal_pos hprime.pos ε _).le
  · intro p _
    change caLocal ε p (m.factorization p)≤caLocal ε p ((∏ p ∈ P, p^e p).factorization p)
    rw [factorization_prime_product P e hP p]
    by_cases hp : p∈P
    · simpa [hp] using hmax p hp (m.factorization p)
    · rw [ite_eq_right hp, caLocal_zero]
      by_cases hprime : p.Prime
      · exact hout p hprime hp _
      · have hz := Nat.factorization_eq_zero_of_not_prime m hprime
        rw [hz, caLocal_zero]

theorem geometric_sum_le_twice {p : ℕ} (hp : 2≤p) (k : ℕ) : (∑ j ∈ range (k+1), (p:ℝ)^j)≤2*(p:ℝ)^k := by
  have hpR : (2:ℝ)≤p := by exact_mod_cast hp
  induction k with
  | zero => norm_num
  | succ k ih => rw [sum_range_succ, pow_succ]; nlinarith [pow_nonneg (show (0:ℝ)≤p from Nat.cast_nonneg p) k]

theorem caLocal_le_geometric {p : ℕ} (hp : p.Prime) (ε : ℝ) (k : ℕ) : caLocal ε p k≤2/((p:ℝ)^ε)^k := by
  have hpR : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hx := Real.rpow_pos_of_pos hpR ε
  have hp0 : (p:ℝ)^k≠0 := pow_ne_zero _ hpR.ne'
  unfold caLocal
  rw [Real.rpow_add hpR, Real.rpow_one, mul_pow]
  apply (div_le_iff₀ (mul_pos (pow_pos hpR _) (pow_pos hx _))).2
  have heq : (2/((p:ℝ)^ε)^k)*((p:ℝ)^k*((p:ℝ)^ε)^k)=2*(p:ℝ)^k := by field_simp
  rw [heq]
  exact geometric_sum_le_twice hp.two_le k

theorem exists_local_ca_maximum {ε : ℝ} (hε : 0<ε) {p : ℕ} (hp : p.Prime) : ∃ e : ℕ, ∀ k, caLocal ε p k≤caLocal ε p e := by
  have hpR : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hx : 1<(p:ℝ)^ε := Real.one_lt_rpow hpR hε
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (2:ℝ) hx
  obtain ⟨e, he, hmax⟩ := (range (K+1)).exists_max_image (caLocal ε p) (by exact ⟨0, by simp⟩)
  refine ⟨e, fun k => ?_⟩
  by_cases hk : k≤K
  · exact hmax k (mem_range.mpr (by omega))
  · have hpow : (2:ℝ)<((p:ℝ)^ε)^k := hK.trans_le (pow_le_pow_right₀ hx.le (by omega : K≤k))
    have hle : caLocal ε p k≤1 := (caLocal_le_geometric hp ε k).trans ((div_le_one (pow_pos (Real.rpow_pos_of_pos (lt_trans zero_lt_one hpR) ε) _)).2 hpow.le)
    exact hle.trans (by simpa [caLocal_zero] using hmax 0 (by simp))

theorem exists_ca_prime_cutoff {ε : ℝ} (hε : 0<ε) : ∃ B : ℕ, ∀ p, p.Prime → B≤p → ∀ k, caLocal ε p k≤1 := by
  have ht := (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 (ht.eventually (Filter.eventually_ge_atTop (2:ℝ)))
  refine ⟨B, fun p hp hBp k => ?_⟩
  by_cases hk : k=0
  · simp [hk, caLocal_zero]
  · have hpow : (2:ℝ)≤((p:ℝ)^ε)^k := (hB p hBp).trans (le_self_pow₀ (by linarith [hB p hBp]) hk)
    exact (caLocal_le_geometric hp ε k).trans ((div_le_one (pow_pos (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) ε) _)).2 hpow)

theorem exists_ca_maximizer {ε : ℝ} (hε : 0<ε) : ∃ N : ℕ, IsCAMaximizer ε N := by
  classical
  obtain ⟨B, hB⟩ := exists_ca_prime_cutoff hε
  let P := (range B).filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hex : ∀ p : ℕ, ∃ e : ℕ, p.Prime → ∀ k, caLocal ε p k≤caLocal ε p e := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨e, he⟩ := exists_local_ca_maximum hε hp; exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose e he using hex
  refine ⟨∏ p ∈ P, p^e p, caMaximizer_of_local ε P e hP (fun p hp => he p (hP p hp)) ?_⟩
  intro p hp hnot
  exact hB p hp (by simpa [P, hp] using hnot)

theorem powerSum_cast_Icc (p a : ℕ) : (powerSum p a:ℝ)=∑ j ∈ Icc 1 a, (p:ℝ)^j := by
  unfold powerSum
  push_cast
  apply sum_bij (fun j _ => j+1)
  · intro j hj; simp only [mem_range] at hj; exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i hi j hj hij; omega
  · intro j hj
    have hj' := mem_Icc.mp hj
    exact ⟨j-1, mem_range.mpr (by omega), by omega⟩
  · intro j _; rfl

theorem caThreshold_rpow {q a : ℕ} (hq : q.Prime) (ha : 1≤a) : (q:ℝ)^(caThreshold q a)=1+1/(powerSum q a:ℝ) := by
  have hqR : (0:ℝ)<q := by exact_mod_cast hq.pos
  have hl : Real.log (q:ℝ)≠0 := ne_of_gt (Real.log_pos (by exact_mod_cast hq.one_lt))
  have hs : (0:ℝ)<powerSum q a := by exact_mod_cast powerSum_pos hq.pos (by omega : 0<a)
  unfold caThreshold
  rw [←powerSum_cast_Icc, Real.rpow_def_of_pos hqR]
  have he : Real.log (q:ℝ)*(Real.log (1+1/(powerSum q a:ℝ))/Real.log (q:ℝ))=Real.log (1+1/(powerSum q a:ℝ)) := by field_simp
  rw [he, Real.exp_log (by positivity)]

theorem caLocal_step {p : ℕ} (hp : p.Prime) (ε : ℝ) (k : ℕ) : caLocal ε p (k+1)*(p:ℝ)^ε=caLocal ε p k*(1+1/(powerSum p (k+1):ℝ)) := by
  have hpR : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hx : (p:ℝ)^ε≠0 := (Real.rpow_pos_of_pos hpR ε).ne'
  have hp0 : (p:ℝ)≠0 := hpR.ne'
  have hs0 : (∑ j ∈ range (k+1), (p:ℝ)^j)≠0 := by
    have : (0:ℝ)<(powerSum p (k+1):ℝ) := by exact_mod_cast powerSum_pos hp.pos (by omega : 0<k+1)
    rw [powerSum_eq] at this
    push_cast at this
    exact (pos_of_mul_pos_right this hpR.le).ne'
  have heq : (powerSum p (k+1):ℝ)=(p:ℝ)*∑ j ∈ range (k+1), (p:ℝ)^j := by rw [powerSum_eq]; push_cast; rfl
  unfold caLocal
  rw [heq, sum_range_succ, Real.rpow_add hpR, Real.rpow_one, mul_pow, mul_pow, pow_succ, pow_succ]
  have hgeom := geom_sum_mul (p:ℝ) (k+1)
  field_simp
  linear_combination -hgeom

theorem prescribed_local_maximum {q a : ℕ} (hq : q.Prime) (ha : 1≤a) : ∀ k, caLocal (caThreshold q a) q k≤caLocal (caThreshold q a) q (a-1) := by
  let ε := caThreshold q a
  let f := caLocal ε q
  have hx : (0:ℝ)<(q:ℝ)^ε := Real.rpow_pos_of_pos (by exact_mod_cast hq.pos) ε
  have hinc : ∀ k, k<a-1 → f k≤f (k+1) := by
    intro k hk
    have hs : (powerSum q (k+1):ℝ)≤powerSum q a := by exact_mod_cast powerSum_mono_index q (by omega : k+1≤a)
    have hsp : (0:ℝ)<powerSum q (k+1) := by exact_mod_cast powerSum_pos hq.pos (by omega : 0<k+1)
    have hg : (q:ℝ)^ε≤1+1/(powerSum q (k+1):ℝ) := by
      rw [caThreshold_rpow hq ha]
      simpa [add_comm] using add_le_add_left (one_div_le_one_div_of_le hsp hs) 1
    have hstep := caLocal_step hq ε k
    have hf := (caLocal_pos hq.pos ε k).le
    change f (k+1)*(q:ℝ)^ε=f k*(1+1/(powerSum q (k+1):ℝ)) at hstep
    nlinarith
  have hdec : ∀ k, a-1≤k → f (k+1)≤f k := by
    intro k hk
    have hs : (powerSum q a:ℝ)≤powerSum q (k+1) := by exact_mod_cast powerSum_mono_index q (by omega : a≤k+1)
    have hsp : (0:ℝ)<powerSum q a := by exact_mod_cast powerSum_pos hq.pos (by omega : 0<a)
    have hg : 1+1/(powerSum q (k+1):ℝ)≤(q:ℝ)^ε := by
      rw [caThreshold_rpow hq ha]
      simpa [add_comm] using add_le_add_left (one_div_le_one_div_of_le hsp hs) 1
    have hstep := caLocal_step hq ε k
    have hf := (caLocal_pos hq.pos ε k).le
    change f (k+1)*(q:ℝ)^ε=f k*(1+1/(powerSum q (k+1):ℝ)) at hstep
    nlinarith
  have hmono : Monotone (fun k => f (min k (a-1))) := by
    apply monotone_nat_of_le_succ
    intro k
    by_cases hk : k<a-1
    · rw [min_eq_left (by omega : k≤a-1), min_eq_left (by omega : k+1≤a-1)]
      exact hinc k hk
    · rw [min_eq_right (by omega : a-1≤k), min_eq_right (by omega : a-1≤k+1)]
  intro k
  by_cases hk : k≤a-1
  · simpa [min_eq_left hk] using hmono hk
  · have hant : AntitoneOn f (Set.Ici (a-1)) := antitoneOn_nat_Ici_of_succ_le hdec
    exact hant (show a-1≤a-1 from le_rfl) (show a-1≤k by omega) (by omega)

theorem exists_prescribed_ca_witness {q a : ℕ} (hq : q.Prime) (ha : 1≤a) : ∃ N : ℕ, IsCAMaximizer (caThreshold q a) N ∧ N.factorization q=a-1 := by
  classical
  let ε := caThreshold q a
  have hε := caThreshold_pos hq ha
  obtain ⟨B, hB⟩ := exists_ca_prime_cutoff hε
  let P := insert q ((range B).filter Nat.Prime)
  have hP : ∀ p ∈ P, p.Prime := by
    intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact hq
    · exact (mem_filter.mp hp).2
  have hex : ∀ p : ℕ, ∃ e : ℕ, p.Prime → ∀ k, caLocal ε p k≤caLocal ε p e := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨e, he⟩ := exists_local_ca_maximum hε hp; exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose e he using hex
  let e' := fun p => if p=q then a-1 else e p
  refine ⟨∏ p ∈ P, p^e' p, caMaximizer_of_local ε P e' hP ?_ ?_, ?_⟩
  · intro p hp k
    by_cases hpq : p=q
    · subst p; simpa [e', ε] using prescribed_local_maximum hq ha k
    · simpa [e', hpq] using he p (hP p hp) k
  · intro p hp hnot k
    apply hB p hp (by
      have : p∉(range B).filter Nat.Prime := fun h => hnot (mem_insert_of_mem h)
      simpa [hp] using this) k
  · rw [factorization_prime_product P e' hP q]; simp [P, e']

theorem exists_prescribed_exception {q a : ℕ} (hq : q.Prime) (ha : 1≤a) : ∃ N : ℕ, N∈exceptional (q^a) ∧ N.factorization q=a-1 ∧ IsCAMaximizer (caThreshold q a) N := by
  obtain ⟨N, hN, hv⟩ := exists_prescribed_ca_witness hq ha
  exact ⟨N, ca_witness_exceptional (caThreshold_pos hq ha) hN hq ha hv, hv, hN⟩
end SuperabundantBounds
