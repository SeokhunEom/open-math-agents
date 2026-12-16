import SigmaSparseProbes

/-! Fixed partitions with a short list of occupied cells retain a single local polynomial relation per cell. -/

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
open SigmaStrip (Wide Probe Pass complexity Weights)
open SigmaGenericPair (atPoint)
variable {u : Ultrafilter ℕ} {N x y : ℕ → ℕ}
variable {J K : Type} {c : ℕ → J} {e d : ℕ}
abbrev Tag := ℕ × ℕ

def bin (e : ℕ) (N x : ℕ → ℕ) (i : ℕ) : Tag :=
  (N i,x i/Nat.nthRoot e (N i))

lemma bounds {n w : ℕ} (p : 0<w) : n/w*w≤ n ∧ n≤ n/w*w+w := by
  refine ⟨Nat.div_mul_le_self ..,?_⟩
  have a := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self (n/w))
  rw [Nat.succ_mul] at a
  exact a.le

lemma width {n : ℕ} (h : 0<e) (p : 0<n) : 0 < Nat.nthRoot e n :=
  (Nat.le_nthRoot_iff h.ne').mpr (by simpa using (show 1≤n from p))

theorem curve (l : Tendsto N u atTop) (h : ¬Wide u N x y) (w : ¬Few u N x) :
    ∃ d,∀ e≥d,Few u N (bin e N x) → On u (bin e N x) x y := by
  obtain ⟨A,r,d,g⟩ := SigmaStripCover.local_bound h
  refine ⟨d+1,?_⟩
  intro e b v
  have p : 0 < e := by omega
  let L := SigmaStripCover.Values N x y A
  let F (j : Tag) (t : ℕ) :=
    t ∈ Set.Icc (j.2*Nat.nthRoot e j.1) (j.2*Nat.nthRoot e j.1+Nat.nthRoot e j.1)
  have u' (j : Tag) : ∃ s : Finset (Probe Unit),∃ z : Finset ℕ,complexity s≤d ∧ z.card≤d ∧
      ∀ a q,0 < j.1 → (a,q)∈L j.1 → F j a → a∈z ∨ ¬Pass s () a q := by
    by_cases k : 0<j.1
    · obtain ⟨s,c,z,m,f⟩ := g j.1 k (j.2*Nat.nthRoot e j.1) (Nat.nthRoot e j.1)
        (SigmaStripCover.power k (by omega : d≤ e) (Nat.pow_nthRoot_le (Or.inl p.ne')))
      exact ⟨s,z,c,m,fun _ _ _ a y => f _ _ a y.1 y.2⟩
    exact ⟨∅,∅,by simp [complexity],by simp,fun _ _ n => False.elim (k n)⟩
  choose s z m a f using u'
  have i : ∀ᶠ j in u,x j ∉ z (bin e N x j) := by
    apply Ultrafilter.eventually_not.mpr
    exact fun y => w (v.choose y a)
  apply pick s m
  filter_upwards [Ultrafilter.mem_coe.mpr r,i,l.eventually (eventually_gt_atTop 0)] with j h' q n
  exact (f (bin e N x j) (x j) (y j) n ⟨j,h',rfl,rfl⟩ (bounds (width p n))).resolve_left q

#print axioms bounds
#print axioms width
#print axioms curve
end
end SigmaLabels
