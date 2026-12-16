import SigmaSparseGap

/-! A common residue class for all four coordinates yields a packet with a polynomial trace in each of the other three coordinates. -/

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

def Ready (A : Chart u N (bin e N x) x y) (R : Chart u N (bin e N x) x r)
    (B : Chart u N (bin e N x) x b) (o : Bool) (C p : ℕ → ℕ) (i : ℕ) :=
  SigmaNewton.Row o (C (N i)) (N i) (x i) (y i) (r i) (b i) ∧ Valid A R B i (p i)

set_option maxHeartbeats 800000 in
lemma assemble (A : Chart u N (bin e N x) x y) (R : Chart u N (bin e N x) x r)
    (B : Chart u N (bin e N x) x b) (h : 0<e) (w : 0<N i)
    (s : Sizes e (5*(m+1)) (N i) (C (N i))) (q : base e (5*(m+1)) (N i) < p i)
    (z : Start N x (mark (bin e N x) p x y r b) {j | Ready A R B o C p j} m i) :
    ∃ g,Packet o (10*e) (N i) (C (N i)) m i x y r b (p i) g := by
  obtain ⟨f,a,d,v⟩ := z
  let g := fun j => f (min j m)
  have g₀ : g 0=i := by simpa [g] using a
  have l (j) : Ready A R B o C p (g j) ∧ N (g j)=N i ∧
      mark (bin e N x) p x y r b (g j)=mark (bin e N x) p x y r b i := d _ (min_le_right j m)
  have eq (j) := unpack (l j).2.2
  have r₀ (j) : Valid A R B (g j) (p i) := by
    have t := (l j).1.2
    rw [(eq j).2.1] at t
    exact t
  have tag (j) : bin e N x (g j)=bin e N x (g 0) := by rw [g₀];exact (eq j).1
  have div (j) : x (g j)/Nat.nthRoot e (N i)=x i/Nat.nthRoot e (N i) := by
    have t := congrArg Prod.snd (eq j).1
    simpa only [bin,(l j).2.1] using t
  have modx (j) : x (g j)%p i=x (g 0)%p i := by rw [g₀];exact (eq j).2.2.1
  have pr := (r₀ 0).1
  refine ⟨g,g₀,pr.pos,s.big.trans (Nat.pow_le_pow_left q.le _),?_,?_,?_,?_,?_⟩
  · intro j
    have t := (l j).1.1
    rw [(l j).2.1] at t
    exact t
  · intro j l a b
    have lt : x (g j)<x (g l) := by simpa only [g,min_eq_left b,min_eq_left (a.le.trans b)] using v j l a b
    exact step s h w q lt ((div j).trans (div l).symm) ((eq j).2.2.1.trans (eq l).2.2.1.symm)
  · exact A.lift g pr (fun j => (r₀ j).2.1) tag modx
      (fun j => by rw [g₀];exact (eq j).2.2.2.1)
  · exact R.lift g pr (fun j => (r₀ j).2.2.1) tag modx
      (fun j => by rw [g₀];exact (eq j).2.2.2.2.1)
  · exact B.lift g pr (fun j => (r₀ j).2.2.2) tag modx
      (fun j => by rw [g₀];exact (eq j).2.2.2.2.2)

theorem packets (l : Tendsto N u atTop) (h : 0<e)
    (a : SigmaEnvelope.Cap C) (v : ¬Few u N x)
    (w : ∀ᶠ i in u,SigmaNewton.Row o (C (N i)) (N i) (x i) (y i) (r i) (b i))
    (A : Chart u N (bin e N x) x y) (R : Chart u N (bin e N x) x r)
    (B : Chart u N (bin e N x) x b) (m : ℕ) :
    ∀ᶠ i in u,∃ P g,Packet o (10*e) (N i) (C (N i)) m i x y r b P g := by
  have t : 0<5*(m+1) := by positivity
  obtain ⟨p,d,z⟩ := prime l h t a (w.mono fun _ h => h.hx.2) A R B
  have f : {i | Ready A R B o C p i}∈u := Ultrafilter.mem_coe.mp
    ((w.and z).mono fun _ s => ⟨s.1,s.2.2⟩)
  filter_upwards [d.start v f m,l.eventually (sizes h t a),l.eventually (eventually_gt_atTop 0),z]
    with i g j k q
  exact ⟨p i,assemble A R B h k j q.1 g⟩

#print axioms assemble
#print axioms packets
end
end SigmaLabels
