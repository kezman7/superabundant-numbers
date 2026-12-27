module
public import SuperabundantBounds.Structure
public import SuperabundantBounds.PrimeArithmetic
@[expose] public section
namespace SuperabundantBounds
open Finset
set_option maxHeartbeats 0

theorem powerSum_mul_sub {p k : ℕ} : (powerSum p k:ℚ)*((p:ℚ)-1)=(p:ℚ)^(k+1)-p := by
  rw [powerSum_eq]; push_cast
  have hh := geom_sum_mul (p:ℚ) k
  rw [pow_succ]
  linear_combination (p:ℚ)*hh

theorem powerSum_shift (p k : ℕ) : powerSum p (k+1)=p*powerSum p k+p := by
  induction k with
  | zero => simp [powerSum]
  | succ k ih =>
    calc
      powerSum p (k+1+1)=powerSum p (k+1)+p^(k+1+1) := powerSum_succ p (k+1)
      _=p*powerSum p k+p+p*p^(k+1) := by rw [ih, pow_succ']
      _=p*(powerSum p k+p^(k+1))+p := by ring
      _=p*powerSum p (k+1)+p := by rw [powerSum_succ]

theorem powerSum_upper {p : ℕ} (hp : 2≤p) (k : ℕ) : powerSum p (k+1)+2≤(p+2)*p^k := by
  induction k with
  | zero => simp [powerSum]
  | succ k ih => rw [powerSum_shift p (k+1), pow_succ]; nlinarith

theorem powerSum_lower_two {p b : ℕ} (hb : 2≤b) : (p+1)*p^(b-1)≤powerSum p b := by
  have he : b=(b-1)+1 := by omega
  conv_rhs => rw [he, powerSum_succ]
  have hl := power_le_powerSum (p := p) (by omega : 0<b-1)
  rw [show b-1+1=b by omega]
  have hp : p^b=p^(b-1)*p := by conv_lhs => rw [he, pow_succ]
  rw [hp]; nlinarith

theorem Superabundant.distanceLower {n q r : ℕ} (hn : Superabundant n) (hq : q.Prime) (hr : r.Prime) (hqr : q<r) (hrn : r∣n) : n.factorization r≤Nat.log r (q^n.factorization q)+1 := by
  by_cases hb : n.factorization r≤1
  · omega
  · have hgain := hn.prime_gain_order hq hr hqr hrn
    have hqfac : (n/r).factorization q=n.factorization q := by rw [Nat.factorization_div hrn, Finsupp.tsub_apply, hr.factorization]; simp [Nat.ne_of_lt hqr]
    have hrfac : (n/r).factorization r=n.factorization r-1 := by rw [Nat.factorization_div hrn, Finsupp.tsub_apply, hr.factorization]; simp
    rw [hqfac, hrfac] at hgain
    have hsum := (primeGain_lt_iff_powerSum_lt hq.pos hr.pos).1 hgain
    rw [show n.factorization r-1+1=n.factorization r by omega] at hsum
    have hl := powerSum_lower_two (p := r) (by omega : 2≤n.factorization r)
    have hu := powerSum_upper hq.two_le (n.factorization q)
    have hcmp : q+2≤r+1 := by omega
    have hpow : r^(n.factorization r-1)≤q^n.factorization q := by
      by_contra hbad
      have hm : (r+1)*q^n.factorization q<(r+1)*r^(n.factorization r-1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have hu' := Nat.mul_le_mul_right (q^n.factorization q) hcmp
      omega
    have hlog := Nat.le_log_of_pow_le hr.one_lt hpow
    omega

def primeBlockGain (p k a : ℕ) : ℚ := 1+((p:ℚ)^a-1)/((p:ℚ)^(k+a+1)-(p:ℚ)^a)
theorem primeBlockGain_den_pos {p : ℕ} (hp : p.Prime) (k a : ℕ) : (0:ℚ)<(p:ℚ)^(k+a+1)-(p:ℚ)^a := by
  apply sub_pos.mpr
  exact pow_lt_pow_right₀ (by exact_mod_cast hp.one_lt) (by omega)

theorem abundancy_prime_pow_block {p : ℕ} (hp : p.Prime) (k a : ℕ) : abundancy (p^(k+a))=abundancy (p^k)*primeBlockGain p k a := by
  have hp0 : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p:ℚ)≠1 := by exact_mod_cast hp.ne_one
  have hd := (primeBlockGain_den_pos hp k a).ne'
  rw [abundancy_prime_pow hp, abundancy_prime_pow hp, geom_sum_eq hp1, geom_sum_eq hp1]
  unfold primeBlockGain
  field_simp
  simp only [pow_add, pow_succ]
  ring

theorem abundancy_mul_prime_block {n p : ℕ} (hn : 0<n) (hp : p.Prime) (a : ℕ) : abundancy (n*p^a)=abundancy n*primeBlockGain p (n.factorization p) a := by
  let k := n.factorization p
  let t := n/p^k
  have ht : t.Coprime p := (Nat.coprime_ordCompl hp (Nat.ne_of_gt hn)).symm
  have hn' : p^k*t=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hnp : n*p^a=p^(k+a)*t := by rw [←hn', pow_add]; ring
  have hab : abundancy n=abundancy (p^k)*abundancy t := by rw [←hn', abundancy_mul_of_coprime (ht.symm.pow_left _)]
  rw [hnp, abundancy_mul_of_coprime (ht.symm.pow_left _), abundancy_prime_pow_block hp, hab]; ring

theorem primeGain_closed {p : ℕ} (hp : p.Prime) (k : ℕ) : primeGain p k=1+((p:ℚ)-1)/((p:ℚ)^(k+2)-p) := by
  have hsum : (powerSum p (k+1):ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt (powerSum_pos hp.pos (by omega : 0<k+1))
  have hd : (p:ℚ)^(k+2)-p≠0 := by
    apply ne_of_gt; apply sub_pos.mpr
    simpa using (pow_lt_pow_right₀ (by exact_mod_cast hp.one_lt : (1:ℚ)<p) (by omega : 1<k+2))
  have hh := powerSum_mul_sub (p := p) (k := k+1)
  rw [show k+1+1=k+2 by omega] at hh
  unfold primeGain
  field_simp
  linear_combination -hh

theorem prime_block_better {q r k a b : ℕ} (hq : q.Prime) (hr : r.Prime) (hA : q^a≤q*(r-1)) (hQ : r^(b+2)≤q^(k+a)) : primeBlockGain q k a<primeGain r b := by
  rw [primeGain_closed hr]
  unfold primeBlockGain
  apply add_lt_add_right
  have hden := primeBlockGain_den_pos hq k a
  have hrR : (r:ℚ)<(r:ℚ)^(b+2) := by simpa using (pow_lt_pow_right₀ (by exact_mod_cast hr.one_lt : (1:ℚ)<r) (by omega : 1<b+2))
  apply (div_lt_div_iff₀ hden (sub_pos.mpr hrR)).2
  have hA' : (q:ℚ)^a≤(q:ℚ)*((r:ℚ)-1) := by
    have hh : ((q^a:ℕ):ℚ)≤((q*(r-1):ℕ):ℚ) := Nat.cast_le.mpr hA
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_sub hr.one_le, Nat.cast_one] using hh
  have hQ' : (r:ℚ)^(b+2)≤(q:ℚ)^(k+a) := by exact_mod_cast hQ
  have hqR : (0:ℚ)<q := by exact_mod_cast hq.pos
  have hrR' : (0:ℚ)≤(r:ℚ)-1 := by
    have hh : (1:ℚ)≤r := by exact_mod_cast hr.one_le
    linarith
  have hprod1 := mul_nonneg (sub_nonneg.mpr hA') (pow_nonneg (Nat.cast_nonneg r) (b+2))
  have hprod2 := mul_nonneg (mul_nonneg hqR.le hrR') (sub_nonneg.mpr hQ')
  have hpow := pow_pos hqR a
  rw [show (q:ℚ)^(k+a+1)=(q:ℚ)^(k+a)*q from pow_succ _ _]
  nlinarith

theorem Superabundant.distanceUpper {n q r : ℕ} (hn : Superabundant n) (hq : q.Prime) (hr : r.Prime) (hqr : q<r) (_hqn : q∣n) : Nat.log r (q^n.factorization q)≤n.factorization r+1 := by
  have hqne : q≠r := Nat.ne_of_lt hqr
  have hqrne : r≠q := hqne.symm
  suffices hcut : q^n.factorization q<r^(n.factorization r+2) by
    have := (Nat.log_lt_iff_lt_pow hr.one_lt (pow_ne_zero _ hq.ne_zero)).2 hcut
    omega
  by_contra hbad
  have hQ : r^(n.factorization r+2)≤q^n.factorization q := by omega
  let a := Nat.log q r+1
  have hAlo : r<q^a := (Nat.log_lt_iff_lt_pow hq.one_lt hr.ne_zero).1 (by dsimp [a]; omega)
  have hAprev : q^(a-1)≤r := by simpa [a] using Nat.pow_log_le_self q hr.ne_zero
  have hAnot : q^(a-1)≠r := by
    intro he
    have hqd : q∣r := by
      by_cases ha1 : a-1=0
      · rw [ha1, pow_zero] at he; exact (hr.ne_one he.symm).elim
      · exact he ▸ dvd_pow_self q ha1
    exact hqne ((Nat.prime_dvd_prime_iff_eq hq hr).1 hqd)
  have hA : q^a≤q*(r-1) := by
    have hh : q^(a-1)≤r-1 := by omega
    have he : a=(a-1)+1 := by dsimp [a]
    rw [he, pow_succ']
    exact Nat.mul_le_mul_left q hh
  have hAhi : q^a≤r^(n.factorization r+2) := by
    have h1 : q*(r-1)≤r*r := (Nat.mul_le_mul_right (r-1) hqr.le).trans (Nat.mul_le_mul_left r (Nat.sub_le r 1))
    have h2 : r*r≤r^(n.factorization r+2) := by simpa [pow_two] using Nat.pow_le_pow_right hr.pos (show 2≤n.factorization r+2 by omega)
    exact hA.trans (h1.trans h2)
  have hak : a≤n.factorization q := (Nat.pow_le_pow_iff_right hq.one_lt).1 (hAhi.trans hQ)
  have hadvd : q^a∣n := (hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn.pos)).2 hak
  let t := n/q^a
  have ht : 0<t := Nat.div_pos (Nat.le_of_dvd hn.pos hadvd) (pow_pos hq.pos _)
  have hta : t*q^a=n := Nat.div_mul_cancel hadvd
  have htfq : t.factorization q=n.factorization q-a := by rw [Nat.factorization_div hadvd, Finsupp.tsub_apply, Nat.factorization_pow]; simp [hq.factorization]
  have htfr : t.factorization r=n.factorization r := by rw [Nat.factorization_div hadvd, Finsupp.tsub_apply, Nat.factorization_pow]; simp [hq.factorization, hqrne]
  have hrec := (superabundant_iff_rat n).1 hn |>.2 (t*r) (Nat.mul_pos ht hr.pos)
    (by calc
      t*r<t*q^a := Nat.mul_lt_mul_of_pos_left hAlo ht
      _=n := hta)
  have habn : abundancy n=abundancy t*primeBlockGain q (t.factorization q) a := by rw [←hta, abundancy_mul_prime_block ht hq]
  rw [habn, abundancy_mul_prime ht hr] at hrec
  have hrec' := (mul_lt_mul_iff_of_pos_left (abundancy_pos ht)).1 hrec
  rw [htfq, htfr] at hrec'
  have hbetter := prime_block_better (k := n.factorization q-a) hq hr hA (by simpa [Nat.sub_add_cancel hak] using hQ)
  exact (not_lt_of_gt hbetter) hrec'

theorem Superabundant.two_prime_cost {n p q : ℕ} (hn : Superabundant n) (hp : p.Prime) (hp2 : 2<p) (hq : q.Prime) (hqn : ¬q∣n) (h2n : 2∣n) (hpn : p∣n) (hqlt : q<2*p) : 1+1/(q:ℚ)<primeGain 2 (n.factorization 2-1)*primeGain p (n.factorization p-1) := by
  have hpne : p≠2 := by omega
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
  have hdvd : 2*p∣n := hcop.mul_dvd_of_dvd_of_dvd h2n hpn
  let t := n/(2*p)
  have ht : 0<t := Nat.div_pos (Nat.le_of_dvd hn.pos hdvd) (by positivity)
  have hte : t*(2*p)=n := Nat.div_mul_cancel hdvd
  have hqfac : t.factorization q=0 := Nat.factorization_eq_zero_of_not_dvd (fun h => hqn (dvd_trans h (Nat.div_dvd_of_dvd hdvd)))
  have htf2 : t.factorization 2=n.factorization 2-1 := by
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, Nat.factorization_mul (by decide) hp.ne_zero]
    simp [Nat.prime_two.factorization, hp.factorization, Ne.symm hpne]
  have htfp : t.factorization p=n.factorization p-1 := by
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, Nat.factorization_mul (by decide) hp.ne_zero]
    simp [Nat.prime_two.factorization, hp.factorization, hpne]
  have htfp' : (t*2).factorization p=t.factorization p := by
    rw [Nat.factorization_mul (Nat.ne_of_gt ht) (by decide), Finsupp.add_apply]
    simp [Nat.prime_two.factorization, hpne]
  have hrec := (superabundant_iff_rat n).1 hn |>.2 (t*q) (Nat.mul_pos ht hq.pos)
    (by calc
      t*q<t*(2*p) := Nat.mul_lt_mul_of_pos_left hqlt ht
      _=n := hte)
  have hnab : abundancy n=(abundancy t*primeGain 2 (t.factorization 2))*primeGain p (t.factorization p) := by
    conv_lhs => rw [←hte, ←mul_assoc]
    rw [abundancy_mul_prime (Nat.mul_pos ht (by decide)) hp, abundancy_mul_prime ht Nat.prime_two, htfp']
  rw [hnab, abundancy_mul_prime ht hq, hqfac] at hrec
  have hqgain : primeGain q 0=1+1/(q:ℚ) := by simp [primeGain, powerSum]
  rw [hqgain, mul_assoc] at hrec
  have hh := (mul_lt_mul_iff_of_pos_left (abundancy_pos ht)).1 hrec
  simpa [htf2, htfp] using hh

theorem primeGain_bound_of_powerSum {p k B : ℕ} (_hp : 0<p) (hB : 0<B) (hbound : B≤powerSum p (k+1)) : primeGain p k≤1+1/(B:ℚ) := by
  unfold primeGain
  exact add_le_add_right (one_div_le_one_div_of_le (by exact_mod_cast hB) (by exact_mod_cast hbound)) 1

theorem Superabundant.terminal_large_cost {n p : ℕ} (hn : Superabundant n) (hp : p.Prime) (hp7 : 7≤p) (hpn : p∣n) (hkp : 2≤n.factorization p) : primeGain 2 (n.factorization 2-1)*primeGain p (n.factorization p-1)≤1+1/((2:ℚ)*p) := by
  have hk2 := hn.ordered Nat.prime_two hp (by omega) hpn
  have hk2pos : 1≤n.factorization 2 := by omega
  have he2 : n.factorization 2-1+1=n.factorization 2 := by omega
  have hep : n.factorization p-1+1=n.factorization p := by omega
  have hp2 : p^2<2^(n.factorization 2+2) := (Nat.pow_le_pow_right hp.pos hkp).trans_lt (hn.twoBound hp hpn)
  have hA : 4*p≤powerSum 2 (n.factorization 2) := by
    have hh := powerSum_two (n.factorization 2)
    have hpow : 2^(n.factorization 2+2)=2*2^(n.factorization 2+1) := by rw [show n.factorization 2+2=(n.factorization 2+1)+1 by omega, pow_succ]; ring
    have hp2orig := hp2
    rw [hpow] at hp2
    by_cases hp9 : 9≤p
    · have hquad := Nat.mul_le_mul_left p hp9
      nlinarith
    · have hpseven : p=7 := by interval_cases p <;> norm_num at *
      subst p
      have hk : 4≤n.factorization 2 := by
        by_contra h
        have hu : 2^(n.factorization 2+2)≤32 := Nat.pow_le_pow_right (by decide : 0<2) (show n.factorization 2+2≤5 by omega)
        norm_num only [show (7:ℕ)^2=49 by decide] at hp2orig
        omega
      have hu := powerSum_mono_index 2 hk
      norm_num [powerSum] at hu ⊢
      omega
  have hB : 5*p≤powerSum p (n.factorization p) := by
    have hh := powerSum_mono_index p hkp
    have hv : powerSum p 2=p+p^2 := by simp [powerSum, Finset.sum_range_succ]
    rw [hv] at hh
    nlinarith
  have h2 : primeGain 2 (n.factorization 2-1)≤1+1/((4:ℚ)*p) := by
    have hh := primeGain_bound_of_powerSum (p := 2) (k := n.factorization 2-1) (by decide) (by positivity : 0<4*p) (by simpa [he2] using hA)
    simpa using hh
  have hpp : primeGain p (n.factorization p-1)≤1+1/((5:ℚ)*p) := by
    have hh := primeGain_bound_of_powerSum (p := p) (k := n.factorization p-1) hp.pos (by positivity : 0<5*p) (by simpa [hep] using hB)
    simpa using hh
  apply (mul_le_mul h2 hpp (primeGain_pos hp.pos _).le (by positivity)).trans
  have hpR : (1:ℚ)≤p := by exact_mod_cast hp.one_le
  have hp0 : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  field_simp
  nlinarith

theorem eq_two_three_of_largest {n : ℕ} (hn : 0<n) (hlargest : ∀ r, r.Prime → r∣n → r≤3) : n=2^n.factorization 2*3^n.factorization 3 := by
  apply Nat.eq_of_factorization_eq (Nat.ne_of_gt hn) (by positivity)
  intro r
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow]
  by_cases hr2 : r=2
  · simp [hr2, Nat.prime_two.factorization, Nat.prime_three.factorization]
  by_cases hr3 : r=3
  · simp [hr3, Nat.prime_two.factorization, Nat.prime_three.factorization]
  have hz : n.factorization r=0 := by
    by_cases hr : r.Prime
    · apply Nat.factorization_eq_zero_of_not_dvd
      intro hrd
      have hle := hlargest r hr hrd
      interval_cases r <;> norm_num at *
    · exact Nat.factorization_eq_zero_of_not_prime n hr
  simp [hz, Nat.prime_two.factorization, Nat.prime_three.factorization, hr2, hr3]

theorem Superabundant.terminal {n p : ℕ} (hn : Superabundant n) (hp : p.Prime) (hpn : p∣n) (hlargest : ∀ r, r.Prime → r∣n → r≤p) (h4 : n≠4) (h36 : n≠36) : n.factorization p=1 := by
  have hkpos := hp.factorization_pos_of_dvd (Nat.ne_of_gt hn.pos) hpn
  by_contra hbad
  have hkp : 2≤n.factorization p := by omega
  have h2n : 2∣n := hn.no_gap hp Nat.prime_two hpn hp.two_le
  by_cases hp2 : p=2
  · subst p
    have h3not : ¬3∣n := by intro h; have := hlargest 3 Nat.prime_three h; omega
    have hk3 : n.factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd h3not
    have hnform := eq_two_three_of_largest hn.pos (by intro r hr hrd; exact (hlargest r hr hrd).trans (by decide))
    simp only [hk3, pow_zero, mul_one] at hnform
    have hk : 3≤n.factorization 2 := by
      by_contra hh
      have he : n.factorization 2=2 := by omega
      rw [he] at hnform
      exact h4 hnform
    have h4dvd : 2^2∣n := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn.pos)).2 (by omega)
    let t := n/4
    have ht : 0<t := Nat.div_pos (Nat.le_of_dvd hn.pos h4dvd) (by decide)
    have htn : t*4=n := Nat.div_mul_cancel h4dvd
    have htf : t.factorization 2=n.factorization 2-2 := by
      change (n/2^2).factorization 2=_
      rw [Nat.factorization_div h4dvd, Finsupp.tsub_apply]
      rw [Nat.factorization_pow_self Nat.prime_two]
    have htf3 : t.factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd (fun h => h3not (dvd_trans h (Nat.div_dvd_of_dvd h4dvd)))
    have hrec := (superabundant_iff_rat n).1 hn |>.2 (t*3) (by positivity)
      (by calc
        t*3<t*4 := Nat.mul_lt_mul_of_pos_left (by decide) ht
        _=n := htn)
    have hnab : abundancy n=abundancy t*primeBlockGain 2 (t.factorization 2) 2 := by
      conv_lhs => rw [←htn]
      exact abundancy_mul_prime_block ht Nat.prime_two 2
    rw [hnab, abundancy_mul_prime ht Nat.prime_three, htf3] at hrec
    have hh := (mul_lt_mul_iff_of_pos_left (abundancy_pos ht)).1 hrec
    rw [htf, primeBlockGain] at hh
    have hpow : (16:ℚ)≤2^(n.factorization 2-2+2+1) := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) (show 4≤n.factorization 2-2+2+1 by omega)
    have hden : (0:ℚ)<2^(n.factorization 2-2+2+1)-2^2 := by linarith
    norm_num only [primeGain, powerSum, Finset.sum_range_one, Nat.cast_ofNat] at hh
    have hfrac : (3:ℚ)/(2^(n.factorization 2-2+2+1)-4)≤1/4 := (div_le_iff₀ hden).2 (by linarith)
    linarith
  have hpgt : 2<p := by have := hp.two_le; omega
  by_cases hp3 : p=3
  · subst p
    have hk2 := hn.ordered Nat.prime_two Nat.prime_three (by decide) hpn
    have hk : 3≤n.factorization 2 := by
      by_contra h
      have he2 : n.factorization 2=2 := by omega
      have he3 : n.factorization 3=2 := by omega
      have hnform := eq_two_three_of_largest hn.pos hlargest
      rw [he2, he3] at hnform
      exact h36 hnform
    have h5not : ¬5∣n := by intro h; have := hlargest 5 (by decide) h; omega
    have hc := hn.two_prime_cost Nat.prime_three (by decide) (by decide : Nat.Prime 5) h5not h2n hpn (by decide)
    have hc2 := primeGain_bound_of_powerSum (p := 2) (k := n.factorization 2-1) (by decide) (by decide : 0<14) (by
      have hh := powerSum_mono_index 2 (show 3≤n.factorization 2-1+1 by omega)
      norm_num [powerSum] at hh ⊢
      exact hh)
    have hc3 := primeGain_bound_of_powerSum (p := 3) (k := n.factorization 3-1) (by decide) (by decide : 0<12) (by
      have hh := powerSum_mono_index 3 (show 2≤n.factorization 3-1+1 by omega)
      norm_num [powerSum] at hh ⊢
      exact hh)
    have hm := mul_le_mul hc2 hc3 (primeGain_pos (by decide : 0<3) _).le (by norm_num)
    norm_num at hm hc
    linarith
  by_cases hp5 : p=5
  · subst p
    have hpow : 25<2^(n.factorization 2+2) := (Nat.pow_le_pow_right (by decide : 0<5) hkp).trans_lt (hn.twoBound (by decide) hpn)
    have hk : 3≤n.factorization 2 := by
      by_contra h
      have hh : 2^(n.factorization 2+2)≤16 := Nat.pow_le_pow_right (by decide : 0<2) (show n.factorization 2+2≤4 by omega)
      omega
    have h7not : ¬7∣n := by intro h; have := hlargest 7 (by decide) h; omega
    have hc := hn.two_prime_cost (by decide : Nat.Prime 5) (by decide) (by decide : Nat.Prime 7) h7not h2n hpn (by decide)
    have hc2 := primeGain_bound_of_powerSum (p := 2) (k := n.factorization 2-1) (by decide) (by decide : 0<14) (by
      have hh := powerSum_mono_index 2 (show 3≤n.factorization 2-1+1 by omega)
      norm_num [powerSum] at hh ⊢
      exact hh)
    have hc5 := primeGain_bound_of_powerSum (p := 5) (k := n.factorization 5-1) (by decide) (by decide : 0<30) (by
      have hh := powerSum_mono_index 5 (show 2≤n.factorization 5-1+1 by omega)
      norm_num [powerSum] at hh ⊢
      exact hh)
    have hm := mul_le_mul hc2 hc5 (primeGain_pos (by decide : 0<5) _).le (by norm_num)
    norm_num at hm hc
    linarith
  have hp7 : 7≤p := by by_contra h; interval_cases p <;> norm_num at *
  obtain ⟨q, hq, hpq, hq2p⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hqne : q≠2*p := by
    intro he
    have h2q : 2∣q := he ▸ dvd_mul_right 2 p
    have hq2 : q=2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 h2q).symm
    omega
  have hqnot : ¬q∣n := by intro h; have := hlargest q hq h; omega
  have hc := hn.two_prime_cost hp hpgt hq hqnot h2n hpn (lt_of_le_of_ne hq2p hqne)
  have hcost := hn.terminal_large_cost hp hp7 hpn hkp
  have hrecip : (1:ℚ)+1/((2:ℚ)*p)≤1+1/(q:ℚ) := by
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by exact_mod_cast hq.pos) (by exact_mod_cast hq2p)
  exact (not_lt_of_ge (hcost.trans hrecip)) hc

theorem hasClassicalStructure : HasClassicalStructure := by
  intro n hn hn1
  let p := n.maxPrimeFac
  have hn2 : 1<n := by have := hn.pos; omega
  have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt hn2
  have hpn : p∣n := Nat.maxPrimeFac_dvd
  have hl : ∀ r, r.Prime → r∣n → r≤p := fun r hr hrd => Nat.le_maxPrimeFac (Nat.ne_of_gt hn.pos) hr hrd
  refine ⟨p, ⟨hn.pos, hp, hpn, hl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun q r hq hr hqr hrn => hn.ordered hq hr hqr hrn
  · exact fun q r hq hr hqr hqn _ => hn.distanceUpper hq hr hqr hqn
  · exact fun q r hq hr hqr _ hrn => hn.distanceLower hq hr hqr hrn
  · exact fun h4 h36 => hn.terminal hp hpn hl h4 h36
  · exact fun r hr hrn => hn.twoBound hr hrn
  · exact fun r hr _ => hn.lowerExponent hp hr hpn
end SuperabundantBounds
