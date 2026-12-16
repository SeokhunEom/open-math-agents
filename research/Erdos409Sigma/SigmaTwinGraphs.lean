import SigmaTwinUnits

/-! Count all rational quadratic input graphs compatible with two prescribed unit slopes and any third unit slope. -/

namespace SigmaTwin
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaTurning (Before nextVal state)
open SigmaDyadic (Edge Transfer)
variable {P Q T : ℚ[X]} {m n v w x : ℚ} {q r a b s t : ℤ}

def Possible (P : ℚ[X]) (m n : ℚ) : Prop := ∃ (Q T V : ℚ[X]) (q r s t a b c : ℤ) (v : ℚ),
  Edge P Q q r a m ∧ Edge Q T r s b n ∧ Edge T V s t c v ∧ UnitAt v

theorem graphs {I : Type} [Fintype I] (p : I → ℚ[X]) (f : Function.Injective p)
    (e : UnitAt m) (d : UnitAt n) (h : ∀ i,Possible (p i) m n) :
    Fintype.card I ≤ 2 := by
  unfold Possible at h
  choose g t v q r s u a b c z k using h
  let w i := origin (q i) (r i) m
  let x i := origin (r i) (s i) n
  let y i := origin (s i) (u i) (z i)
  let L i := (p i).coeff 2
  have j : Rows L (fun i => (g i).coeff 2) (fun i => (t i).coeff 2) w x y m n := by
    refine ⟨fun i => unit_lead (k i).1 e,fun i => unit_lead (k i).2.1 d,
      fun i => unit_lead (k i).2.2.1 (k i).2.2.2,fun i => unit_origin (k i).1 e,
      fun i => unit_origin (k i).2.1 d,fun i => unit_origin (k i).2.2.1 (k i).2.2.2,e,d,?_,?_⟩
    · exact fun i => (match_coeffs (k i).1.map).step (match_coeffs (k i).2.1.map)
    exact fun i => (match_coeffs (k i).2.1.map).step (match_coeffs (k i).2.2.1.map)
  have r : Function.Injective fun i => (L i,w i) := by
    intro i l o
    exact f ((match_coeffs (k i).1.map).eq (match_coeffs (k l).1.map)
      (k i).1.map.1 (k l).1.map.1 o)
  by_contra! big
  obtain ⟨i,l,g,h₁,h₂,h₃⟩ := Fintype.two_lt_card_iff.mp big
  exact j.two i l g (mt (@r _ _) h₁) (mt (@r _ _) h₂) (mt (@r _ _) h₃)

theorem list (e : UnitAt m) (d : UnitAt n)
    (G : Finset ℚ[X]) (h : ∀ P ∈ G,Possible P m n) : G.card ≤ 2 := by
  simpa using graphs (fun P : ↥G => P.val) Subtype.val_injective e d (fun P => h _ P.property)

#print axioms graphs
#print axioms list
end
end SigmaTwin
