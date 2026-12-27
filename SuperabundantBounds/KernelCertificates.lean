module
public import SuperabundantBounds.FiniteEnumeration
@[expose] public section
namespace SuperabundantBounds
set_option maxHeartbeats 0
inductive WitnessTree where
  | empty
  | node (entry : ℕ × ℕ) (left right : WitnessTree)
  deriving DecidableEq

def WitnessTree.entries : WitnessTree → List (ℕ × ℕ)
  | .empty => []
  | .node x l r => l.entries++x::r.entries

def WitnessTree.lookup : WitnessTree → ℕ → (ℕ × ℕ) → (ℕ × ℕ)
  | .empty, _, fallback => fallback
  | .node x l r, n, fallback => if x.1≤n then r.lookup n x else l.lookup n fallback

theorem WitnessTree.lookup_mem (tree : WitnessTree) (n : ℕ) (fallback : ℕ × ℕ) : tree.lookup n fallback∈tree.entries ∨ tree.lookup n fallback=fallback := by
  induction tree generalizing fallback with
  | empty => simp [WitnessTree.lookup]
  | node x l r ihl ihr =>
    by_cases hx : x.1≤n
    · simp only [WitnessTree.lookup, ite_eq_left hx]
      have hh := ihr x
      simp only [WitnessTree.entries, List.mem_append, List.mem_cons]
      tauto
    · simp only [WitnessTree.lookup, ite_eq_right hx]
      have hh := ihl fallback
      simp only [WitnessTree.entries, List.mem_append, List.mem_cons]
      tauto

def ArithmeticRows (R : List (ℕ × ℕ)) : Prop := ∀ x ∈ R, 0<x.1 ∧ fastSigma x.1=x.2
instance (R : List (ℕ × ℕ)) : Decidable (ArithmeticRows R) := inferInstanceAs (Decidable (∀ x ∈ R, 0<x.1 ∧ fastSigma x.1=x.2))
def OrderedRows (R : List (ℕ × ℕ)) : Prop := ∀ x ∈ R, ∀ y ∈ R, x.1<y.1 → x.2*y.1<y.2*x.1
instance (R : List (ℕ × ℕ)) : Decidable (OrderedRows R) := inferInstanceAs (Decidable (∀ x ∈ R, ∀ y ∈ R, x.1<y.1 → x.2*y.1<y.2*x.1))
def DominatesPair (w x : ℕ × ℕ) : Prop := 0<w.1 ∧ w.1≤x.1 ∧ x.2*w.1≤w.2*x.1
instance (w x : ℕ × ℕ) : Decidable (DominatesPair w x) := inferInstanceAs (Decidable (0<w.1 ∧ w.1≤x.1 ∧ x.2*w.1≤w.2*x.1))

theorem records_superabundant_of_domination (R : List (ℕ × ℕ)) (tree : WitnessTree) (T : ℕ) (harith : ArithmeticRows R) (horder : OrderedRows R) (htree : tree.entries=R) (hone : (1,1)∈R) (hT : ∀ x ∈ R, x.1≤T) (hcover : ∀ s, Superabundant s → s≤T → DominatesPair (tree.lookup s (1,1)) (s,sigma s)) : ∀ x ∈ R, Superabundant x.1 := by
  intro x hx
  have hxp := (harith x hx).1
  have hxs : sigma x.1=x.2 := (fastSigma_eq_sigma (Nat.ne_of_gt hxp)).symm.trans (harith x hx).2
  apply (superabundant_iff_rat x.1).2
  refine ⟨hxp, fun m hm hmx => ?_⟩
  obtain ⟨s, hs, hsm, hdom⟩ := exists_superabundant_dominator m hm
  have hsT := hsm.trans (hmx.le.trans (hT x hx))
  let w := tree.lookup s (1,1)
  have hw := hcover s hs hsT
  change 0<w.1 ∧ w.1≤s ∧ sigma s*w.1≤w.2*s at hw
  have hwmem : w∈R := by
    rcases tree.lookup_mem s (1,1) with h|h
    · rwa [htree] at h
    · simpa [w,h] using hone
  have hws : sigma w.1=w.2 := (fastSigma_eq_sigma (Nat.ne_of_gt hw.1)).symm.trans (harith w hwmem).2
  have hsdom : abundancy s≤abundancy w.1 := by
    apply (div_le_div_iff₀ (by exact_mod_cast hs.pos : (0:ℚ)<s) (by exact_mod_cast hw.1 : (0:ℚ)<w.1)).2
    change (sigma s:ℚ)*w.1≤(sigma w.1:ℚ)*s
    rw [hws]
    exact_mod_cast hw.2.2
  have hwrlt : w.1<x.1 := hw.2.1.trans_lt (hsm.trans_lt hmx)
  have hablt : abundancy w.1<abundancy x.1 := by
    apply (div_lt_div_iff₀ (by exact_mod_cast hw.1 : (0:ℚ)<w.1) (by exact_mod_cast hxp : (0:ℚ)<x.1)).2
    change (sigma w.1:ℚ)*x.1<(sigma x.1:ℚ)*w.1
    rw [hws,hxs]
    exact_mod_cast horder w hwmem x hx hwrlt
  exact hdom.trans hsdom |>.trans_lt hablt

theorem not_superabundant_of_pair_certificate (W : List (ℕ × ℕ)) (tree : WitnessTree) (harith : ArithmeticRows W) (htree : tree.entries=W) (hone : (1,1)∈W) {n s : ℕ} (hs : sigma n=s) (hcert : 0<(tree.lookup (n-1) (1,1)).1 ∧ (tree.lookup (n-1) (1,1)).1<n ∧ s*(tree.lookup (n-1) (1,1)).1≤(tree.lookup (n-1) (1,1)).2*n) : ¬Superabundant n := by
  let w := tree.lookup (n-1) (1,1)
  have hw : w∈W := by
    rcases tree.lookup_mem (n-1) (1,1) with h|h
    · rwa [htree] at h
    · simpa [w,h] using hone
  have hws : sigma w.1=w.2 := (fastSigma_eq_sigma (Nat.ne_of_gt (harith w hw).1)).symm.trans (harith w hw).2
  apply not_superabundant_of_witness hcert.1 hcert.2.1
  rw [hs,hws]
  exact hcert.2.2
end SuperabundantBounds
