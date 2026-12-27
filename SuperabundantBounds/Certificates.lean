module
public import SuperabundantBounds.LowerBounds
public import SuperabundantBounds.Envelopes

/-!
# Soundness of finite domination certificates

The criteria below are proved in Lean, but the large Python data file has
NOT been turned into an inhabitant of these criteria in this project.
In particular this file does not claim |F(81)|=91 or M(81)=the tabulated value.
-/

@[expose] public section
namespace SuperabundantBounds
open Finset

def CoversExceptions (C : Finset ℕ) (d : ℕ) : Prop :=
  ∀ n ∈ exceptional d, n ∈ C

def VerifiedExceptions (R : Finset ℕ) (d : ℕ) : Prop :=
  ∀ n ∈ R, n ∈ exceptional d

def DominationCertificate (C R : Finset ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ n ∈ C, n ∉ R → 0 < w n ∧ w n < n ∧ sigma n * w n ≤ sigma (w n) * n

theorem exceptions_eq_verified (C R : Finset ℕ) (d : ℕ) (w : ℕ → ℕ)
    (hcover : CoversExceptions C d) (hverified : VerifiedExceptions R d)
    (hcert : DominationCertificate C R w) : exceptional d = (R : Set ℕ) := by
  apply Set.Subset.antisymm
  · intro n hn
    by_contra hnot
    obtain ⟨hwpos, hwlt, hw⟩ := hcert n (hcover n hn) hnot
    exact not_superabundant_of_witness hwpos hwlt hw hn.1
  · exact fun _ hn => hverified _ hn

theorem last_exception_of_certificate (C R : Finset ℕ) (d N : ℕ) (w : ℕ → ℕ)
    (hcover : CoversExceptions C d) (hverified : VerifiedExceptions R d)
    (hcert : DominationCertificate C R w) (hN : N ∈ R)
    (hmax : ∀ n ∈ R, n ≤ N) : IsLastException d N := by
  have heq := exceptions_eq_verified C R d w hcover hverified hcert
  constructor
  · rw [heq]
    exact hN
  · intro n hn
    rw [heq] at hn
    exact hmax n hn

theorem M_of_certificate (C R : Finset ℕ) (d N : ℕ) (w : ℕ → ℕ)
    (hcover : CoversExceptions C d) (hverified : VerifiedExceptions R d)
    (hcert : DominationCertificate C R w) (hN : N ∈ R)
    (hmax : ∀ n ∈ R, n ≤ N) : M d = N :=
  M_eq_of_last (last_exception_of_certificate C R d N w hcover hverified hcert hN hmax)

theorem card_of_certificate (C R : Finset ℕ) (d : ℕ) (w : ℕ → ℕ)
    (hcover : CoversExceptions C d) (hverified : VerifiedExceptions R d)
    (hcert : DominationCertificate C R w) : (exceptional d).ncard = R.card := by
  rw [exceptions_eq_verified C R d w hcover hverified hcert]
  exact Set.ncard_coe_finset R

end SuperabundantBounds
