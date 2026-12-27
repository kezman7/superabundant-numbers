module
public import SuperabundantBounds.CAConstruction
@[expose] public section
namespace SuperabundantBounds
set_option maxHeartbeats 0

def IsSmallestCAMaximizer (ε : ℝ) (N : ℕ) : Prop :=
  IsCAMaximizer ε N ∧ ∀ m, IsCAMaximizer ε m → N≤m

theorem exists_smallest_ca_maximizer {ε : ℝ} (hε : 0<ε) : ∃ N, IsSmallestCAMaximizer ε N := by
  classical
  have hex := exists_ca_maximizer hε
  exact ⟨Nat.find hex,Nat.find_spec hex,fun m hm => Nat.find_min' hex hm⟩

theorem caValue_pos {n : ℕ} (hn : 0<n) (ε : ℝ) : 0<caValue ε n := by
  exact div_pos (by exact_mod_cast sigma_pos hn) (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)

theorem caValue_mul_of_coprime {m n : ℕ} (h : m.Coprime n) (ε : ℝ) :
    caValue ε (m*n)=caValue ε m*caValue ε n := by
  unfold caValue sigma
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h]
  push_cast
  rw [Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring

theorem powerSum_strictMono_index {p : ℕ} (hp : 0<p) : StrictMono (powerSum p) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [powerSum_succ]
  exact Nat.lt_add_of_pos_right (pow_pos hp _)

theorem prescribed_local_strict_before {q a k : ℕ} (hq : q.Prime) (ha : 1≤a) (hk : k<a-1) :
    caLocal (caThreshold q a) q k<caLocal (caThreshold q a) q (a-1) := by
  let ε := caThreshold q a
  have hsmall : (0:ℝ)<powerSum q (k+1) := by exact_mod_cast powerSum_pos hq.pos (by omega : 0<k+1)
  have hsum : (powerSum q (k+1):ℝ)<powerSum q a := by
    exact_mod_cast powerSum_strictMono_index hq.pos (by omega : k+1<a)
  have hg : (q:ℝ)^ε<1+1/(powerSum q (k+1):ℝ) := by
    rw [caThreshold_rpow hq ha]
    exact add_lt_add_right (one_div_lt_one_div_of_lt hsmall hsum) 1
  have hstep := caLocal_step hq ε k
  have hf := caLocal_pos hq.pos ε k
  have hx := Real.rpow_pos_of_pos (by exact_mod_cast hq.pos : (0:ℝ)<q) ε
  have hnext : caLocal ε q k<caLocal ε q (k+1) := by nlinarith
  exact hnext.trans_le (prescribed_local_maximum hq ha (k+1))

/-- The least global CA maximizer has exactly the prescribed exponent. -/
theorem smallest_ca_prescribed_valuation {q a N : ℕ} (hq : q.Prime) (ha : 1≤a)
    (hN : IsSmallestCAMaximizer (caThreshold q a) N) : N.factorization q=a-1 := by
  let ε := caThreshold q a
  let k := N.factorization q
  let U := N/q^k
  let R := q^(a-1)*U
  have hNp : 0<N := hN.1.1
  have hUp : 0<U := Nat.ordCompl_pos q (Nat.ne_of_gt hNp)
  have hUcop : q.Coprime U := Nat.coprime_ordCompl hq (Nat.ne_of_gt hNp)
  have hdecomp : q^k*U=N := Nat.ordProj_mul_ordCompl_eq_self N q
  have hRp : 0<R := Nat.mul_pos (pow_pos hq.pos _) hUp
  have hNvalue : caValue ε N=caLocal ε q k*caValue ε U := by
    conv_lhs => rw [←hdecomp]
    rw [caValue_mul_of_coprime (hUcop.pow_left _) ε, caValue_prime_pow hq]
  have hRvalue : caValue ε R=caLocal ε q (a-1)*caValue ε U := by
    change caValue ε (q^(a-1)*U)=_
    rw [caValue_mul_of_coprime (hUcop.pow_left _) ε, caValue_prime_pow hq]
  have hvalues : caValue ε N≤caValue ε R := by
    rw [hNvalue,hRvalue]
    exact mul_le_mul_of_nonneg_right (prescribed_local_maximum hq ha k) (caValue_pos hUp ε).le
  have hRmax : IsCAMaximizer ε R := by
    refine ⟨hRp,fun m hm => ?_⟩
    change caValue ε m≤caValue ε R
    exact (hN.1.2 m hm).trans hvalues
  have hmin := hN.2 R hRmax
  have hkle : k≤a-1 := by
    by_contra hbad
    have hlt : R<N := by
      calc
        R<q^k*U := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hq.one_lt (by omega)) hUp
        _=N := hdecomp
    omega
  have hkge : a-1≤k := by
    by_contra hbad
    have hstrict : caValue ε N<caValue ε R := by
      rw [hNvalue,hRvalue]
      exact mul_lt_mul_of_pos_right (prescribed_local_strict_before hq ha (by omega : k<a-1)) (caValue_pos hUp ε)
    have hmax := hN.1.2 R hRp
    change caValue ε R≤caValue ε N at hmax
    exact (not_lt_of_ge hmax) hstrict
  exact Nat.le_antisymm hkle hkge

theorem exists_smallest_prescribed_ca_witness {q a : ℕ} (hq : q.Prime) (ha : 1≤a) :
    ∃ N, IsSmallestCAMaximizer (caThreshold q a) N ∧ N.factorization q=a-1 ∧ N∈exceptional (q^a) := by
  obtain ⟨N,hN⟩ := exists_smallest_ca_maximizer (caThreshold_pos hq ha)
  have hv := smallest_ca_prescribed_valuation hq ha hN
  exact ⟨N,hN,hv,ca_witness_exceptional (caThreshold_pos hq ha) hN.1 hq ha hv⟩
end SuperabundantBounds
