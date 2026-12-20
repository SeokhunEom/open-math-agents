import SigmaPadGuard

/-! A common listed evaluation protects the unit, seed and all permitted successors. -/

namespace SigmaPad
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaTables (Broad constants plain atIndex)
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes
open SigmaProbes (lift sample form combine compose tables equation tensor)
open SigmaCoarse SigmaPeak
open SigmaShift (line row)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}
variable {V : ℕ → (I → ℚ) → Prop} {m n : ℕ} {Y : I → A p l}
variable {E D H : ℕ → I → ℚ} {J : ℕ → I → A p l} {F : SigmaJets.System (K p l)}
variable {C : ℕ → I → I → ℚ} {W : ℕ → (Cube I → ℚ) → Prop}
variable {B : I → I → U u} {R : Type} [CommRing R]

def Anchor (p : ℕ) (u : Ultrafilter ℕ) (N : ℕ → ℕ) (Z : ℕ → I → ℚ) (E : ℕ → I → ℚ) :=
  Small u N plain E ∧ ∀ᶠ i in u,padicNorm p (form (E i) (Z i))≤1

lemma anchor (w : LinearIndependent (K p l) (line Y))
    (g : Anchor p u N (sample (row Y)) E) :
    ∃ j,Light p u N j ∧ ∀ᶠ i in u,Box p (E i) ((p:ℚ)^j i) := by
  apply envelope l p
  apply SigmaShift.orthogonal w (SigmaProbes.tables l g.1)
  have q := (mkA (p:=p) l _).mpr (cheap l g.2)
  rw [←form_lift,lift_sample] at q
  exact q

theorem round_all (Y : I → A p l) (h : Light p u N j) :
    ∃ G : ℕ → I → ℚ,Small u N plain G ∧ ∀ᶠ i in u,
      Box p (sample (row Y) i-G i) (((p:ℚ)^(j i+1))⁻¹) := by
  have t : Light p u N (fun _ => 1) := SigmaRange.const l (p^1)
  choose b s v using fun i => precision_round (Y i) (h.add t)
  exact ⟨fun n i => b i n,SigmaLookup.tuple s,eventually_all.mpr v⟩

theorem protect (w : LinearIndependent (K p l) (line Y))
    (v : Rules u N (tensor (row Y) (row Y) (row Y)) W)
    (g : Anchor p u N (sample (row Y)) E) (d : Anchor p u N (sample (row Y)) D)
    (h : Anchor p u N (sample (row Y)) H) :
    ∃ G : ℕ → I → ℚ,Small u N plain G ∧
      ∀ᶠ i in u,Guard p (W i) (sample (row Y) i) (E i) (D i) (H i) (G i) := by
  obtain ⟨c,r,y⟩ := anchor w g
  obtain ⟨a,u₁,z⟩ := anchor w d
  obtain ⟨b,u₂,t⟩ := anchor w h
  obtain ⟨k,x,f⟩ := issue w v ((r.add u₁).add u₂)
  obtain ⟨G,q,m⟩ := round_all Y x
  refine ⟨G,q,?_⟩
  filter_upwards [f,m,y,z,t,g.2,d.2,h.2] with i F M A B C α β γ
  exact certify F M (larger A (by simp;omega)) (larger B (by simp;omega))
    (larger C (by simp)) α β γ

#print axioms anchor
#print axioms round_all
#print axioms protect
end
end SigmaPad
