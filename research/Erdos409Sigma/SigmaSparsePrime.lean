import SigmaSparseCount

/-! A common prime simultaneously avoids the three nonzero slopes. Encoding the four residues still needs only a sublinear list. -/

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

lemma select {α β : Type} [Nonempty β] {f : Filter α} {P : α → β → Prop}
    (h : ∀ᶠ i in f,∃ b,P i b) : ∃ y : α → β,∀ᶠ i in f,P i (y i) := by
  let a (i : α) := if g : ∃ b,P i b then g.choose else Classical.arbitrary β
  refine ⟨a,?_⟩
  filter_upwards [h] with i s
  unfold a
  rw [dite_eq_left s]
  exact s.choose_spec

def Chart.size (a : Chart u N c x y) (i : ℕ) :=
  (slope a.P (a.W (c i) (x i)) (y i)).natAbs

lemma Chart.stats (a : Chart u N c x y) :
    ∀ᶠ i in u,0<a.size i ∧ a.size i ≤ N i^a.k ∧ ∀ m : ℕ,¬m ∣ a.size i → a.good i m := by
  filter_upwards [a.simple] with i h
  exact ⟨h.2.1,h.2.2,fun _ t => ⟨h.1,fun g => t (by simpa [Chart.size] using Int.natAbs_dvd_natAbs.mpr g)⟩⟩

theorem prime (l : Tendsto N u atTop) (h : 0<e) (v : 0<t)
    (a : SigmaEnvelope.Cap C) (w : ∀ᶠ i in u,x i≤ C (N i)*N i)
    (A : Chart u N (bin e N x) x y) (R : Chart u N (bin e N x) x r)
    (B : Chart u N (bin e N x) x b) :
    ∃ p : ℕ → ℕ,Few u N (mark (bin e N x) p x y r b) ∧
      ∀ᶠ i in u,base e t (N i) < p i ∧ Valid A R B i (p i) := by
  let M := A.k+R.k+B.k
  let k := (10*e)*M
  have g := sizes h v a
  have batch : ∀ᶠ n in atTop,∃ S,Batch S (base e t n) (k+1) :=
    g.mono fun _ j => SigmaLinear.batch _ (pow_pos (Nat.zero_lt_of_lt j.large) _)
  obtain ⟨S,q⟩ := select batch
  have z : ∀ᶠ i in u,∃ p∈S (N i),base e t (N i) < p ∧ Valid A R B i p := by
    filter_upwards [A.stats,R.stats,B.stats,l.eventually g,l.eventually q] with i j m n s f
    have w' : 1<base e t (N i) := Nat.one_lt_pow v.ne' s.large
    have f' : A.size i*R.size i*B.size i ≤ base e t (N i)^k := by
      apply (Nat.mul_le_mul (Nat.mul_le_mul j.2.1 m.2.1) n.2.1).trans
      rw [←pow_add,←pow_add,show k=(10*e)*M from rfl,pow_mul]
      exact Nat.pow_le_pow_left s.big M
    obtain ⟨p,d,g'⟩ := SigmaLinear.avoid f w'
      (Nat.mul_pos (Nat.mul_pos j.1 m.1) n.1) f'
    exact ⟨p,d,(f.2 p d).2.1,(f.2 p d).1,j.2.2 p (fun u => g'
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left u _) _)),
      m.2.2 p (fun u => g' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right u _) _)),
      n.2.2 p (fun u => g' (dvd_mul_of_dvd_right u _))⟩
  obtain ⟨p,u⟩ := select z
  exact ⟨p,Few.marked A R B (inputs l h v a w q (u.mono fun _ h => h.1))
    (u.mono fun _ h => h.2.2),u.mono fun _ h => h.2⟩

#print axioms select
#print axioms Chart.stats
#print axioms prime
end
end SigmaLabels
