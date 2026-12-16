import SigmaTwinColumns

/-! A prescribed pair of 2-adic unit slopes allows at most two different rows. -/

namespace SigmaTwin
noncomputable section
open Finset
open scoped Classical
variable {I S : Type} [CommRing S] {A : Subring (I → ℚ)}
variable {m n : ℚ} {L M U w x y : I → ℚ}

lemma Rows.line [Fintype I] (h : Rows L M U w x y m n) :
    ∃ v : Subring.closure (entries L M U w x y m n), Spanned v := by
  let A := Subring.closure (entries L M U w x y m n)
  let l : A := ⟨L,Subring.subset_closure (by simp [entries])⟩
  let r : A := ⟨M,Subring.subset_closure (by simp [entries])⟩
  let u : A := ⟨U,Subring.subset_closure (by simp [entries])⟩
  let a : A := ⟨w,Subring.subset_closure (by simp [entries])⟩
  let b : A := ⟨x,Subring.subset_closure (by simp [entries])⟩
  let c : A := ⟨y,Subring.subset_closure (by simp [entries])⟩
  let g : A := ⟨fun _ => m,Subring.subset_closure (by simp [entries])⟩
  let t : A := ⟨fun _ => n,Subring.subset_closure (by simp [entries])⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := reduce
    (l:=l) (r:=r) (u:=u) (a:=a) (b:=b) (c:=c) (g:=g) (t:=t)
    h rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨c,generate (red A) h₆ ?_⟩
  intro v e
  simp only [entries,Set.mem_insert_iff,Set.mem_singleton_iff] at e
  rcases e with e|e|e|e|e|e|e|e
  · rw [show v=l from Subtype.ext e,h₁];exact .zero _
  · rw [show v=r from Subtype.ext e,h₂];exact .zero _
  · rw [show v=u from Subtype.ext e,h₃];exact .zero _
  · rw [show v=a from Subtype.ext e,h₄];exact .zero _
  · rw [show v=b from Subtype.ext e,h₅];exact .zero _
  · rw [show v=c from Subtype.ext e];exact .self _
  · rw [show v=g from Subtype.ext e,h₇];exact .one _
  rw [show v=t from Subtype.ext e,h₈];exact .one _

theorem Rows.two [Fintype I] (h : Rows L M U w x y m n) (i j k : I)
    (p : (L i,w i) ≠ (L j,w j)) (q : (L i,w i) ≠ (L k,w k))
    (r : (L j,w j) ≠ (L k,w k)) : False := by
  let A := Subring.closure (entries L M U w x y m n)
  have s : ∀ a b,(L a,w a) ≠ (L b,w b) → sep A a b := by
    intro a b e
    by_cases eq : L a=L b
    · exact ⟨⟨w,Subring.subset_closure (by simp [entries])⟩,fun y => e (Prod.ext eq y)⟩
    exact ⟨⟨L,Subring.subset_closure (by simp [entries])⟩,eq⟩
  obtain ⟨_,d⟩ := h.line
  exact h.bdd.two d (s _ _ p) (s _ _ q) (s _ _ r)

#print axioms Rows.line
#print axioms Rows.two
end
end SigmaTwin
