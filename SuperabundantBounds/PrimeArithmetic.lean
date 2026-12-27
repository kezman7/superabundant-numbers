module
public import SuperabundantBounds.Core
@[expose] public section
namespace SuperabundantBounds
open Finset

def powerSum (p k : ℕ) : ℕ := ∑ j ∈ range k, p^(j+1)
def primeGain (p k : ℕ) : ℚ := 1+1/(powerSum p (k+1) : ℚ)

theorem powerSum_pos {p k : ℕ} (hp : 0<p) (hk : 0<k) : 0<powerSum p k := by
  apply lt_of_lt_of_le hp
  change p ≤ ∑ j ∈ range k, p^(j+1)
  have hh := single_le_sum (f := fun j : ℕ => p^(j+1)) (fun j _ => Nat.zero_le _) (a := 0) (mem_range.mpr hk)
  norm_num only at hh
  simpa only [pow_one] using hh

theorem powerSum_succ (p k : ℕ) : powerSum p (k+1)=powerSum p k+p^(k+1) := sum_range_succ _ _
theorem powerSum_eq (p k : ℕ) : powerSum p k=p*∑ j ∈ range k, p^j := by
  simp only [powerSum, pow_succ', mul_sum]
theorem primeGain_pos {p : ℕ} (hp : 0<p) (k : ℕ) : 0<primeGain p k := by
  have h : (0:ℚ)<powerSum p (k+1) := by exact_mod_cast powerSum_pos hp (by omega : 0<k+1)
  exact add_pos zero_lt_one (one_div_pos.mpr h)
theorem powerSum_strictMono_base {p q k : ℕ} (_hp : 0<p) (hpq : p<q) (hk : 0<k) : powerSum p k<powerSum q k := by
  apply sum_lt_sum
  · intro j _; exact Nat.pow_le_pow_left hpq.le _
  · exact ⟨0, mem_range.mpr hk, by simpa using hpq⟩
theorem powerSum_mono_index (p : ℕ) : Monotone (powerSum p) := by
  apply monotone_nat_of_le_succ
  intro k; rw [powerSum_succ]; omega

theorem primeGain_antitone {p q a b : ℕ} (hp : 0<p) (hpq : p<q) (hab : a≤b) : primeGain q b<primeGain p a := by
  have hs := (powerSum_strictMono_base hp hpq (by omega : 0<a+1)).trans_le (powerSum_mono_index q (by omega : a+1≤b+1))
  have hsp : (0:ℚ)<powerSum p (a+1) := by exact_mod_cast powerSum_pos hp (by omega : 0<a+1)
  have hsq : (powerSum p (a+1):ℚ)<powerSum q (b+1) := by exact_mod_cast hs
  simpa [primeGain, add_comm] using add_lt_add_left (one_div_lt_one_div_of_lt hsp hsq) 1

theorem abundancy_mul_of_coprime {m n : ℕ} (h : m.Coprime n) : abundancy (m*n)=abundancy m*abundancy n := by
  unfold abundancy sigma
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h]
  push_cast; ring

theorem abundancy_prime_pow {p k : ℕ} (hp : p.Prime) : abundancy (p^k)=(∑ j ∈ range (k+1), (p:ℚ)^j)/(p:ℚ)^k := by
  unfold abundancy sigma
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  norm_cast

theorem abundancy_prime_pow_succ {p : ℕ} (hp : p.Prime) (k : ℕ) : abundancy (p^(k+1))=abundancy (p^k)*primeGain p k := by
  rw [abundancy_prime_pow hp, abundancy_prime_pow hp]
  have hp0 : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  have hs0 : (∑ j ∈ range (k+1), (p:ℚ)^j)≠0 := by
    apply ne_of_gt
    have : (1:ℚ)≤∑ j ∈ range (k+1), (p:ℚ)^j := by
      simpa using (single_le_sum (f := fun j => (p:ℚ)^j) (fun j _ => pow_nonneg (Nat.cast_nonneg p) j) (show 0∈range (k+1) by simp))
    linarith
  have heq : (powerSum p (k+1):ℚ)=(p:ℚ)*∑ j ∈ range (k+1), (p:ℚ)^j := by rw [powerSum_eq]; push_cast; rfl
  have hgeom := geom_sum_mul (p:ℚ) (k+1)
  rw [primeGain, heq, sum_range_succ]
  field_simp
  linear_combination -((p:ℚ)^(k+1))*hgeom

theorem abundancy_mul_prime {n p : ℕ} (hn : 0<n) (hp : p.Prime) : abundancy (n*p)=abundancy n*primeGain p (n.factorization p) := by
  let k := n.factorization p
  let t := n/p^k
  have ht : t.Coprime p := (Nat.coprime_ordCompl hp (Nat.ne_of_gt hn)).symm
  have hn' : p^k*t=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hnp : n*p=p^(k+1)*t := by rw [←hn', pow_succ]; ring
  have hab : abundancy n=abundancy (p^k)*abundancy t := by rw [←hn', abundancy_mul_of_coprime (ht.symm.pow_left _)]
  rw [hnp, abundancy_mul_of_coprime (ht.symm.pow_left _), abundancy_prime_pow_succ hp, hab]
  ring

theorem Superabundant.prime_gain_order {n q r : ℕ} (hn : Superabundant n) (hq : q.Prime) (hr : r.Prime) (hqr : q<r) (hrn : r∣n) : primeGain q ((n/r).factorization q)<primeGain r ((n/r).factorization r) := by
  let t := n/r
  have ht : 0<t := Nat.div_pos (Nat.le_of_dvd hn.pos hrn) hr.pos
  have htr : t*r=n := Nat.div_mul_cancel hrn
  have hlt : t*q<n := by rw [←htr]; exact Nat.mul_lt_mul_of_pos_left hqr ht
  have hrec := (superabundant_iff_rat n).1 hn |>.2 (t*q) (Nat.mul_pos ht hq.pos) hlt
  rw [←htr, abundancy_mul_prime ht hq, abundancy_mul_prime ht hr] at hrec
  exact (mul_lt_mul_iff_of_pos_left (abundancy_pos ht)).1 hrec

theorem Superabundant.ordered {n q r : ℕ} (hn : Superabundant n) (hq : q.Prime) (hr : r.Prime) (hqr : q<r) (hrn : r∣n) : n.factorization r≤n.factorization q := by
  by_contra hbad
  have hk : n.factorization q<n.factorization r := Nat.lt_of_not_ge hbad
  have hqne : q≠r := Nat.ne_of_lt hqr
  have hdivfac := Nat.factorization_div hrn
  have hqfac : (n/r).factorization q=n.factorization q := by rw [hdivfac, Finsupp.tsub_apply, hr.factorization]; simp [hqne]
  have hrfac : (n/r).factorization r=n.factorization r-1 := by rw [hdivfac, Finsupp.tsub_apply, hr.factorization]; simp
  have hgain := hn.prime_gain_order hq hr hqr hrn
  rw [hqfac, hrfac] at hgain
  have hreverse := primeGain_antitone hq.pos hqr (show n.factorization q≤n.factorization r-1 by omega)
  exact (not_lt_of_gt hreverse) hgain

theorem Superabundant.no_gap {n p r : ℕ} (hn : Superabundant n) (hp : p.Prime) (hr : r.Prime) (hpn : p∣n) (hrp : r≤p) : r∣n := by
  rcases eq_or_lt_of_le hrp with h|h
  · simpa [h] using hpn
  · apply (hr.dvd_iff_one_le_factorization (Nat.ne_of_gt hn.pos)).2
    exact (hp.factorization_pos_of_dvd (Nat.ne_of_gt hn.pos) hpn).trans_le (hn.ordered hr hp h hpn)

theorem primeGain_lt_iff_powerSum_lt {p q a b : ℕ} (hp : 0<p) (hq : 0<q) : primeGain p a<primeGain q b ↔ powerSum q (b+1)<powerSum p (a+1) := by
  have hp' : (0:ℚ)<powerSum p (a+1) := by exact_mod_cast powerSum_pos hp (by omega : 0<a+1)
  have hq' : (0:ℚ)<powerSum q (b+1) := by exact_mod_cast powerSum_pos hq (by omega : 0<b+1)
  unfold primeGain
  rw [add_lt_add_iff_left, one_div_lt_one_div hp' hq']
  exact_mod_cast Iff.rfl

theorem power_le_powerSum {p k : ℕ} (hk : 0<k) : p^k≤powerSum p k := by
  unfold powerSum
  have hh := single_le_sum (f := fun j => p^(j+1)) (fun j _ => Nat.zero_le _) (mem_range.mpr (show k-1<k by omega))
  simpa [show k-1+1=k by omega] using hh

theorem powerSum_two (k : ℕ) : powerSum 2 k+2=2^(k+1) := by
  induction k with
  | zero => simp [powerSum]
  | succ k ih => rw [powerSum_succ, pow_succ]; omega

theorem Superabundant.twoBound {n r : ℕ} (hn : Superabundant n) (hr : r.Prime) (hrn : r∣n) : r^n.factorization r<2^(n.factorization 2+2) := by
  by_cases hr2 : r=2
  · subst r; exact Nat.pow_lt_pow_right (by decide : 1<2) (by omega)
  · have hrlt : 2<r := by have := hr.two_le; omega
    have hgain := hn.prime_gain_order Nat.prime_two hr hrlt hrn
    have hfac := Nat.factorization_div hrn
    have h2fac : (n/r).factorization 2=n.factorization 2 := by rw [hfac, Finsupp.tsub_apply, hr.factorization]; simp [Ne.symm hr2]
    have hrfac : (n/r).factorization r=n.factorization r-1 := by rw [hfac, Finsupp.tsub_apply, hr.factorization]; simp
    have hrpos := hr.factorization_pos_of_dvd (Nat.ne_of_gt hn.pos) hrn
    rw [h2fac, hrfac] at hgain
    have hsum := (primeGain_lt_iff_powerSum_lt (by decide : 0<2) hr.pos).1 hgain
    rw [show n.factorization r-1+1=n.factorization r by omega] at hsum
    have hpow := power_le_powerSum (p := r) hrpos
    have ht := powerSum_two (n.factorization 2+1)
    rw [Nat.add_assoc] at ht
    exact hpow.trans_lt (hsum.trans_le (Nat.le_of_lt (Nat.lt_of_lt_of_eq (by omega : powerSum 2 (n.factorization 2+1)<powerSum 2 (n.factorization 2+1)+2) ht)))

theorem abundancy_prime_pow_double {p : ℕ} (hp : p.Prime) (k : ℕ) : abundancy (p^(2*k+1))=abundancy (p^k)*(1+1/(p:ℚ)^(k+1)) := by
  have hp0 : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p:ℚ)≠1 := by exact_mod_cast hp.ne_one
  rw [abundancy_prime_pow hp, abundancy_prime_pow hp, geom_sum_eq hp1, geom_sum_eq hp1]
  have he : 2*k+1=k+(k+1) := by omega
  have he' : 2*k+1+1=(k+1)+(k+1) := by omega
  rw [he', he, pow_add, pow_add, pow_succ]
  field_simp; ring

theorem abundancy_mul_prime_double {n p : ℕ} (hn : 0<n) (hp : p.Prime) : abundancy (n*p^(n.factorization p+1))=abundancy n*(1+1/(p:ℚ)^(n.factorization p+1)) := by
  let k := n.factorization p
  let t := n/p^k
  have ht : t.Coprime p := (Nat.coprime_ordCompl hp (Nat.ne_of_gt hn)).symm
  have hn' : p^k*t=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have heq : n*p^(n.factorization p+1)=p^(2*k+1)*t := by
    change n*p^(k+1)=_
    rw [←hn', show 2*k+1=k+(k+1) by omega, pow_add]; ring
  have hab : abundancy n=abundancy (p^k)*abundancy t := by rw [←hn', abundancy_mul_of_coprime (ht.symm.pow_left _)]
  rw [heq, abundancy_mul_of_coprime (ht.symm.pow_left _), abundancy_prime_pow_double hp, hab]; ring

theorem primeGain_le {p : ℕ} (hp : 0<p) (k : ℕ) : primeGain p k≤1+1/(p:ℚ) := by
  have hle : p≤powerSum p (k+1) := by
    unfold powerSum
    have hh := single_le_sum (f := fun j : ℕ => p^(j+1)) (fun j _ => Nat.zero_le _) (a := 0) (show 0∈range (k+1) by simp)
    simpa using hh
  unfold primeGain
  exact add_le_add_right (one_div_le_one_div_of_le (by exact_mod_cast hp) (by exact_mod_cast hle)) 1

theorem Superabundant.primePower_cutoff {n p q : ℕ} (hn : Superabundant n) (hp : p.Prime) (hq : q.Prime) (hpn : p∣n) : p<q^(n.factorization q+1) := by
  by_contra hbad
  have hle : q^(n.factorization q+1)≤p := by omega
  have hqp : q≠p := by
    intro h; subst p
    have hk := hq.factorization_pos_of_dvd (Nat.ne_of_gt hn.pos) hpn
    have hh : q^2≤q^(n.factorization q+1) := Nat.pow_le_pow_right hq.pos (by omega)
    have hsq : q<q^2 := by simpa using Nat.pow_lt_pow_right hq.one_lt (by decide : 1<2)
    omega
  have hlt : q^(n.factorization q+1)<p := by
    apply lt_of_le_of_ne hle
    intro he
    have hqd : q∣p := he ▸ dvd_pow_self q (by omega : n.factorization q+1≠0)
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).1 hqd)
  let t := n/p
  have ht : 0<t := Nat.div_pos (Nat.le_of_dvd hn.pos hpn) hp.pos
  have htp : t*p=n := Nat.div_mul_cancel hpn
  have hqfac : t.factorization q=n.factorization q := by
    change (n/p).factorization q=_
    rw [Nat.factorization_div hpn, Finsupp.tsub_apply, hp.factorization]; simp [hqp]
  have hmpos : 0<t*q^(n.factorization q+1) := Nat.mul_pos ht (pow_pos hq.pos _)
  have hmn : t*q^(n.factorization q+1)<n := by
    calc
      t*q^(n.factorization q+1)<t*p := Nat.mul_lt_mul_of_pos_left hlt ht
      _=n := htp
  have hrec := (superabundant_iff_rat n).1 hn |>.2 _ hmpos hmn
  have hdouble := abundancy_mul_prime_double ht hq
  rw [hqfac] at hdouble
  have habn : abundancy n=abundancy t*primeGain p (t.factorization p) := by rw [←htp, abundancy_mul_prime ht hp]
  rw [hdouble, habn] at hrec
  have hrec' := (mul_lt_mul_iff_of_pos_left (abundancy_pos ht)).1 hrec
  have hsmall : (1+1/(p:ℚ))<1+1/(q:ℚ)^(n.factorization q+1) := by
    apply add_lt_add_right
    apply one_div_lt_one_div_of_lt (pow_pos (by exact_mod_cast hq.pos) _)
    exact_mod_cast hlt
  exact (not_lt_of_ge (primeGain_le hp.pos (t.factorization p))) (hsmall.trans hrec')

theorem Superabundant.lowerExponent {n p r : ℕ} (hn : Superabundant n) (hp : p.Prime) (hr : r.Prime) (hpn : p∣n) : Nat.log r p≤n.factorization r := by
  have hcut := hn.primePower_cutoff hp hr hpn
  have hlog := (Nat.log_lt_iff_lt_pow hr.one_lt hp.ne_zero).2 hcut
  omega
end SuperabundantBounds
