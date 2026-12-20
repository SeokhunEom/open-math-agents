import SigmaGaleFibers

/-! Convert each large fiber into a sample with the required degree of avoidance. -/

namespace SigmaGale
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaVolumeModel SigmaRelativeBudget SigmaSum
open IntermediateField
open SigmaCopies (pull pull_at)
open SigmaGenericPair (variableAt)
open SigmaTables (constants constantField plain Broad)
open SigmaLookup (rate rate_top Small)
open SigmaDune (Seed base)
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {V a m w : ℕ → ℕ} {l : Tendsto V u atTop}
variable {I J A : Type} {T : Set (U u)} {s : ℕ → A → ℕ}
variable {c : ℕ → J} {f : ℕ → Fin 1 → ℕ} {d k : ℕ}
variable {X Y : U u} {ε : ℝ}

lemma packets (s : Seed l a) (h : Small u V plain c) (e : Cheap m)
    {r : ℕ → ℕ} (p : ∀ i,r i≤ m (V i))
    {H : Type} {b : ℕ → H} {Y : Set ℕ} (y : Y∈u)
    (agree : ∀ i∈Y,∀ j∈Y,V i=V j → c i=c j → r i=r j → b i=b j) :
    Packets u V (single a) b := by
  intro X w d
  obtain ⟨n,j,t,S,l,f⟩ := fibers s h e p (inter_mem w y) (2*d)
  choose z k h₁ h₂ h₃ h₄ using fun i : S => f i i.property
  obtain ⟨m,g⟩ := Nat.exists_eq_succ_of_ne_zero (show Fintype.card S≠0 by
    rw [Fintype.card_coe];omega)
  let q := (Fintype.equivFinOfCardEq g).symm
  let v := z ∘ q
  refine ⟨⟨d,m,v⟩,⟨?_,?_,?_⟩,rfl,fun i => (k (q i)).1⟩
  · exact fun i j => (h₁ (q i)).trans (h₁ (q j)).symm
  · exact fun i j => agree _ (k (q i)).2 _ (k (q j)).2
      ((h₁ _).trans (h₁ _).symm) ((h₂ _).trans (h₂ _).symm) ((h₃ _).trans (h₃ _).symm)
  apply sparse (a ∘ v)
  · intro i j r
    apply q.injective
    exact Subtype.ext ((h₄ _).symm.trans (r.trans (h₄ _)))
  rw [Fintype.card_fin,←g,Fintype.card_coe]
  exact l.le

#print axioms packets
end
end SigmaGale
