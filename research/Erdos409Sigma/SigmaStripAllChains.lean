import SigmaStripSystem

/-! All six-transition prime chains with a subpower coordinate multiplier are covered at some one of the first four rows. -/

namespace SigmaStripCover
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
open SigmaStrip (Probe complexity Pass)
open SigmaStripSample (Spread)
open SigmaGenericPair (Diffuse)
open SigmaSieve (Chain)

variable {n m d b e k w : ℕ} {E F : Finset Pair} {V W : Set Pair}
variable {X Y : Set ℕ} {u : Ultrafilter ℕ} {N q a : ℕ → ℕ} {Q A : ℕ → ℕ → ℕ}
variable {j : ℕ}
variable {B : ℕ → ℕ}

def Bound (d n b : ℕ) :=
  ∃ (E : Finset Pair) (V : Set Pair), E.card^50 ≤ d*n^49 ∧ Narrow n d V ∧
    ∀ a q : ℕ → ℕ, Chain n 6 a q → (∀ j≤5,q j≤ b*n ∧ a j≤ b*n) →
      ∃ j≤3,Mark E V (q j) (a j)

lemma Bound.increase (h : Bound d n b) (p : 0 < n) (s : d≤ e) : Bound e n b := by
  obtain ⟨E,V,z,t,r⟩ := h
  exact ⟨E,V,z.trans (Nat.mul_le_mul_right _ s),t.larger p s,r⟩

abbrev Record := ℕ × (Fin 7 → ℕ) × (Fin 7 → ℕ)

def readAt (x : Fin 7 → ℕ) (j : ℕ) := if p : j < 7 then x ⟨j,p⟩ else 0

lemma read (a : ℕ → ℕ) (j : ℕ) (p : j < 7) :
    readAt (fun i => a i.val) j=a j := dite_eq_left p

theorem cover (g : SigmaEnvelope.Cap B) : ∃ d,∀ᶠ n in atTop,Bound d n (B n) := by
  obtain ⟨t,onto⟩ := exists_surjective_nat Record
  let N := fun i => (t i).1
  let Q := fun j i => readAt (t i).2.1 j
  let A := fun j i => readAt (t i).2.2 j
  let X := {i | ∀ j≤3, SigmaFrameSample.Visit (B (N i)) (N i) (Q j i) (A j i) (Q (j+1) i) (A (j+1) i)
    (Q (j+2) i) (A (j+2) i) (Q (j+3) i) (A (j+3) i)}
  obtain ⟨d,f⟩ := system (Q:=Q) (A:=A) (N:=N) (X:=X) g (fun _ b => b)
  refine ⟨d,?_⟩
  filter_upwards [f] with n h
  obtain ⟨E,V,r,s,y⟩ := h
  refine ⟨E,V,r,s,?_⟩
  intro a q c w
  obtain ⟨i,eq⟩ := onto (n,(fun j => q j.val),(fun j => a j.val))
  have k : N i=n := by simp [N,eq]
  have q' (j) (l : j < 7) : Q j i=q j := by simp only [Q,eq,read q j l]
  have a' (j) (l : j < 7) : A j i=a j := by simp only [A,eq,read a j l]
  have u : i∈X := by
    intro j b
    rw [k,q' j (by omega),a' j (by omega),q' (j+1) (by omega),a' (j+1) (by omega),
      q' (j+2) (by omega),a' (j+2) (by omega),q' (j+3) (by omega),a' (j+3) (by omega)]
    simpa only [Nat.zero_add] using SigmaCubicDensity.visit c (C:=B n) (i:=0)
      ⟨by decide,fun j e => by simpa using w j e⟩ b
  obtain ⟨j,b,m⟩ := y i u k
  exact ⟨j,b,by rwa [q' j (by omega),a' j (by omega)] at m⟩

#print axioms Bound.increase
#print axioms read
#print axioms cover
end
end SigmaStripCover
