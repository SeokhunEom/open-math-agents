import SigmaSparsePacket

/-! Diagonalize over the packet length while keeping the first row fixed. All normalized gaps are then smaller than every positive power of the scale. -/

namespace SigmaLabels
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
open SigmaLinear (Batch slope)
variable {u : Ultrafilter ℕ} {N x y r b p C : ℕ → ℕ}
variable {c : ℕ → Tag} {n d m k e t : ℕ}
variable {o : Bool} {i j l : ℕ}
open SigmaGenericPair (pair)
open SigmaNewton (Row Grid Track)
variable {M : ℕ → ℕ} {g : ℕ → ℕ → ℕ}

lemma diag (l : Tendsto N u atTop) {P : ℕ → ℕ → Prop} (h : ∀ m,∀ᶠ i in u,P i m) :
    ∃ M : ℕ → ℕ,Tendsto M u atTop ∧ ∀ᶠ i in u,P i (M i) := by
  let M := fun i => Nat.findGreatest (P i) (N i)
  refine ⟨M,tendsto_atTop.mpr (fun m => ?_),?_⟩
  · filter_upwards [h m,l.eventually (eventually_ge_atTop m)] with i v g
    exact Nat.le_findGreatest (P:=P i) g v
  filter_upwards [h 0] with i v
  exact Nat.findGreatest_spec (P:=P i) (Nat.zero_le _) v

abbrev picked (a : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (j i : ℕ) := a (g i j)

lemma grid (t : Tendsto M u atTop)
    (v : ∀ᶠ i in u,Packet o k (N i) (C (N i)) (M i) i x y r b (p i) (g i)) :
    Grid u N p (picked x g) := by
  intro j l a
  have h : ∀ᶠ i in u,∃ f : ℕ,0<f ∧ x (g i j)+p i*f=x (g i l) ∧ f^(M i)≤N i := by
    filter_upwards [v,t.eventually (eventually_ge_atTop l)] with i w s
    exact w.gap j l a s
  obtain ⟨f,s⟩ := select h
  refine ⟨f,s.mono (fun _ d => ⟨d.1,d.2.1⟩),fun d => ?_⟩
  filter_upwards [s,t.eventually (eventually_ge_atTop d)] with i w a
  exact (Nat.pow_le_pow_right w.1 a).trans w.2.2

lemma track (v : ∀ᶠ i in u,SigmaArc.Trace (p i)
    (fun j => (x (g i j):ℤ)) (fun j => (y (g i j):ℤ))) (d : ℕ) :
    Track u p (picked x g) (picked y g) d := by
  obtain ⟨F,f⟩ := select (v.mono fun _ t => t d)
  exact ⟨F,fun j => f.mono fun _ w => w j⟩

theorem blocked (l : Tendsto N u atTop) (c : SigmaEnvelope.Cap C)
    (d : AlgebraicIndependent (Base l) (pair u r b))
    (h : ∀ m,∀ᶠ i in u,∃ P g,Packet o k (N i) (C (N i)) m i x y r b P g) : False := by
  obtain ⟨M,t,a⟩ := diag l h
  obtain ⟨p,w⟩ := select a
  obtain ⟨f,v⟩ := select w
  let g := fun i j => if j=0 then i else f i j
  have s : ∀ᶠ i in u,Packet o k (N i) (C (N i)) (M i) i x y r b (p i) (g i) := by
    filter_upwards [v] with i q
    have e : g i=f i := by
      ext j
      by_cases z : j=0
      · simp [z,g,q.start]
      simp [g,z]
    rwa [e]
  exact SigmaNewton.exclude (x:=picked x g) (y:=picked y g) (r:=picked r g) (b:=picked b g)
    (o:=o) (k:=k) (p:=p) l c (s.mono fun _ z => z.pos) (s.mono fun _ z => z.big)
    (grid t s) (fun j => s.mono fun _ z => z.row j) (track (s.mono fun _ z => z.ty) _)
    (track (s.mono fun _ z => z.tr) _) (track (s.mono fun _ z => z.tb) _) (by
      have e (z : ℕ → ℕ) : picked z g 0=z := by ext i;simp [picked,g]
      rwa [e,e])

#print axioms diag
#print axioms grid
#print axioms track
#print axioms blocked
end
end SigmaLabels
