import SigmaRouteWindow

/-! Choose a basis from the observed pairs at the new level and close their span under a forward step. -/

namespace SigmaRoute
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (constants plain)
open SigmaLookup (Small rate rate_top)
open SigmaRange (Dash)
open SigmaQuint (Offset origin here pick next node zero)
open SigmaGenericPair (variableAt)
open SigmaTri (field val source)
open SigmaPackBox (width)
variable {d k m n : ℕ} {u : Ultrafilter ℕ} {N V L J : ℕ → ℕ} {l : Tendsto N u atTop}
variable {A Q : ℕ → ℕ → ℕ} {T : Set (U u)} {x : U u}
open SigmaQuint (rows span Basis)
open SigmaBox (locus Natural)
variable {j : Offset u N} {x₀ : U u} {I : Type} {Z : I → U u}

lemma first (h : Captures l A Q T) : node A Q (zero l)∈field l T := by
  have a := h.initial
  change SigmaUltralog.N u (fun i => A i 0*Q i 0^2)∈field l T at a
  rw [SigmaRank.eval_state] at a
  exact a

lemma row_locus (w : Window u N d A Q) (h : Captures l A Q T)
    (e : x₀∈rows l A Q T) : x₀∈locus l T := by
  rcases e with rfl|⟨b,p,rfl|rfl⟩
  · refine ⟨one_mem _,fun _ => 1,l.eventually (eventually_atTop.2 ⟨1,fun n a =>
      one_le_pow₀ a⟩),?_⟩
    unfold variableAt
    simp only [Nat.cast_one]
    exact map_one (SigmaVojta.liftQ u)
  · exact ⟨(h.step b p).2.1,(w.natural b).1⟩
  exact ⟨(h.step b p).1,(w.natural b).2⟩

theorem basis (w : Window u N d A Q) (h : Captures l A Q T)
    (b : SigmaBox.Preserves l (locus l T) k) :
    ∃ (I : Type) (_ : Fintype I) (Z : I → U u),Basis l A Q T Z := by
  obtain ⟨D,e,s,t⟩ := exists_linearIndependent (constants l) (rows l A Q T)
  let P := Submodule.span (constants l) (locus l T)
  have : FiniteDimensional (constants l) P :=
    SigmaBox.finite_locus l h.finite h.natural b
  let f : D → P := fun x => ⟨x.val,Submodule.subset_span (row_locus w h (e x.property))⟩
  have li : LinearIndependent (constants l) f := LinearIndependent.of_comp P.subtype t
  have := li.finite
  refine ⟨D,Fintype.ofFinite D,Subtype.val,t,fun j => e j.property,?_⟩
  intro x hx
  unfold span
  rw [Subtype.range_coe,s]
  exact Submodule.subset_span hx

lemma beginAt (e : Basis l A Q T Z) (h : Captures l A Q T) :
    here A (zero l)∈span l Z ∧ here Q (zero l)∈span l Z :=
  ⟨e.covers _ (.inr ⟨_,first h,.inl rfl⟩),e.covers _ (.inr ⟨_,first h,.inr rfl⟩)⟩

lemma basis_inside (e : Basis l A Q T Z) (w : Window u N d A Q) (h : Captures l A Q T)
    (a : x₀∈span l Z) : x₀∈field l T :=
  SigmaBox.combination (fun i => row_locus w h (e.holds i)) a

lemma move (e : Basis l A Q T Z) (w : Window u N d A Q) (h : Captures l A Q T)
    (a : here A j∈span l Z) (q : here Q j∈span l Z)
    (b : ∀ k : ℕ,∀ᶠ i in u,(j.val i+1)^k ≤ N i) :
    val u (next A) j∈span l Z ∧ val u (next Q) j∈span l Z := by
  have y : node A Q j∈field l T := SigmaBox.state (basis_inside e w h q) (basis_inside e w h a)
  let t : Offset u N := ⟨fun i => j.val i+1,b⟩
  have v : node A Q t∈field l T := (h.step j y).2.2
  exact ⟨e.covers _ (.inr ⟨_,v,.inl rfl⟩),e.covers _ (.inr ⟨_,v,.inr rfl⟩)⟩

#print axioms row_locus
#print axioms basis
#print axioms beginAt
#print axioms basis_inside
#print axioms move
end
end SigmaRoute
