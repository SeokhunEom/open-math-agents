import SigmaTreePacking

/-! All coded paths at one score form a list of subpower size. -/

namespace SigmaTree
noncomputable section
open Filter Finset SigmaProbes SigmaMinor SigmaIndex
open SigmaForecast (Duo)
open scoped Classical
variable {p n m j k i a b h : ℕ} {I : Type}
variable {D E F : ℕ → Duo I} {M : Model I}
variable [Fintype I]
variable {α β : Type} {S U : Finset α} {x y : α}
variable {z : α → ℕ → Duo I} {len : α → ℕ}

abbrev Code (I : Type) (k : ℕ) := Fin (2^(2*k)) → I → ℚ

def Checks (C : Code I k) (D : ℕ → Duo I) (n : ℕ) :=
  ∀ p : Fin (2^(2*k)),p.val.Prime → ∀ j< n,padicNorm p.val (form (D j).2 (C p))=1

def box (M : Model I) (C : Code I k) (a : ℕ) : Set (ℕ → Duo I) :=
  {f | ∃ D n,Path M D n ∧ Checks C D n ∧ M.score D n=a ∧ recordRow M D n=f}

theorem bound {C : Code I k} {s : Finset (ℕ → Duo I)} (h : (s:Set _) ⊆ box M C a)
    (t : s.Nonempty) : s.card^k ≤ cap I M.box := by
  choose! z l w v e q using fun f (m : f∈s) => (show ∃ D n,Path M D n ∧ Checks C D n ∧
    M.score D n=a ∧ recordRow M D n=f from h m)
  obtain ⟨f,u⟩ := t
  apply Family.bound (z:=z) (len:=l) _ u
  refine ⟨w,?_,?_⟩
  · intro x b y g n
    have r : Link M (z x) (l x) (z y) (l y) := ⟨(e x b).trans (e y g).symm,n⟩
    exact (q x b).symm.trans ((r.recordRow_eq (w x b) (w y g)).trans (q y g))
  intro x b y g i m d p r c
  exact ⟨C ⟨p,c⟩,v x b ⟨p,c⟩ r i m,v y g ⟨p,c⟩ r i d⟩

theorem finite (M : Model I) (C : Code I k) (a : ℕ) (t : 0< k) :
    ∃ s : Finset (ℕ → Duo I),s.card^k ≤ cap I M.box ∧ ∀ f∈box M C a,f∈s := by
  have q : (box M C a).Finite := by
    by_contra y
    obtain ⟨s,m,e⟩ := Set.Infinite.exists_subset_card_eq y (cap I M.box+1)
    have v := bound m (card_pos.mp (by omega))
    exact (Nat.not_succ_le_self _) (by
      rw [e] at v
      exact (Nat.le_self_pow t.ne' _).trans v)
  refine ⟨q.toFinset,?_,fun _ m => q.mem_toFinset.mpr m⟩
  rcases q.toFinset.eq_empty_or_nonempty with h|h
  · simp [h,zero_pow t.ne']
  exact bound (M:=M) (C:=C) (a:=a) (by simp) h

#print axioms bound
#print axioms finite
end
end SigmaTree
