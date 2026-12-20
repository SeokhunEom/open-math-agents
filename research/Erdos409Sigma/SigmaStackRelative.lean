import SigmaStackTables
import SigmaStackHom

/-! Linear independence with a uniform label allowance survives stacking. -/

namespace SigmaStack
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
open SigmaLinear hiding rational
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (constants plain)
open SigmaWidePath (Tables)
open SigmaGenericPair (pair)
open SigmaSharp (belongs)
open SigmaPackBox (Low Fit width controlled)
open SigmaThreeMin (Step)
open SigmaBorder (High Scale Order)
open SigmaShortRank (pool)
variable {I J : Type} {d k m n : ℕ} {f g h : ℕ → U u} {r : ℕ → ℕ → ℚ}
variable {a q b c z w : ℕ → ℕ → ℕ}
variable {x y t : U u} {W : Submodule (constants l) (U u)}
variable (p : Stack u v)
include p

lemma Stack.tables (l : Tendsto N u atTop) (h : ∀ j,f j∈Tables l) :
    p.hom f∈Tables (p.top l) :=
  read_mk.mpr (p.small l fun j => (h j : Small u N plain (f j).rep))

lemma Stack.li [Fintype I] (l : Tendsto N u atTop) {z : ℕ → I → U u}
    (h : ∀ j,∀ c : ℕ → (I → ℚ),Short k u N c → LinearIndependent (lookup l c) (z j)) :
    LinearIndependent (Tables (p.top l)) (fun t => p.hom (fun j => z j t)) := by
  let y (j i : ℕ) (t : I) := (z j t).rep i
  have e : SigmaShortRank.vector v (gather y)=(fun t => p.hom (fun j => z j t)) := rfl
  rw [←e]
  by_contra d
  obtain ⟨f,m,n⟩ := (SigmaShortRank.dep_iff (c:=plain) (l:=p.top l)).mp d
  obtain ⟨V,a,b⟩ := m k
  obtain ⟨j,c⟩ := all_rows p (n.and b)
  simp only [SigmaShortRank.Annuls,gather_pair,size] at c
  let w := f ∘ Nat.pair j
  have w₀ : Short k u N w := ⟨fun n => V n (),a.mono fun _ i => i (),
    c.mono fun _ i => i.2⟩
  have eq : SigmaShortRank.vector u (y j)=z j := funext fun _ => mk_rep _
  have s : Small u N w w := SigmaLookup.table u N w (fun _ x => x)
  have g := (SigmaShortRank.dep_iff (c:=w) (l:=l) (y:=y j)).mpr
    ⟨w,s,c.mono fun _ b => b.1⟩
  rw [eq] at g
  exact g (h j w w₀)

#print axioms Stack.tables
#print axioms Stack.li
end
end SigmaStack
