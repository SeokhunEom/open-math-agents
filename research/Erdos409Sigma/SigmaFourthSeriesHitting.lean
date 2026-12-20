import SigmaFourthSeriesLength

/-! One sublinear set meets every logarithmically long chain with the two required prime bounds. -/

namespace SigmaFourthSeries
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
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaFourthCap (Track scope)
open SigmaWidePath (suffix)
open SigmaTrack (read read_iff atZ Interior word word_suffix size tail failure avoids encode)
open SigmaCorrespondence (Linear)
open SigmaControlled (Both)
open SigmaRecurrence (atStep Follows)
variable {A T : ℕ → ℕ → ℕ} {d e m n j α β : ℕ} {a q r b z M p k : ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v : ℤ}

theorem obstruction (w₀ : α<β) (N M : ℕ → ℕ) (A Q : ℕ → ℕ → ℕ) :
    ∃ (D : ℕ) (V : ℕ → Finset ℕ),RareList V ∧
      ∀ i,ample α β N M A Q D i → ¬avoids N M A Q V i := by
  by_contra h
  have : (avoid (α:=α) (β:=β) N M A Q).NeBot := by
    rw [Filter.neBot_iff,ne_eq,←Filter.empty_mem_iff_bot]
    rintro ⟨D,V,r,t⟩
    exact h ⟨D,V,r,t⟩
  let u := Ultrafilter.of (avoid (α:=α) (β:=β) N M A Q)
  have get {P : ℕ → Prop} (e : {i | P i} ∈ avoid (α:=α) (β:=β) N M A Q) : ∀ᶠ i in u,P i :=
    Ultrafilter.of_le _ e
  have a (D : ℕ) : ∀ᶠ i in u,ample α β N M A Q D i :=
    get ⟨D,_,rare_empty,fun _ p _ => p⟩
  have l : Tendsto N u atTop := tendsto_atTop.mpr fun D => (a D).mono fun _ p => p.1
  have m : Tendsto M u atTop := tendsto_atTop.mpr fun D => (a D).mono fun i p =>
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans p.2.1
  have b (p : ℕ → ℕ) (e : ∀ᶠ i in u,p i ≤ 4*M i+4) :
      Broad u N (fun i => A i (p i)*Q i (p i)^2) := by
    intro k V g
    have t : ∀ᶠ i in u,avoids N M A Q V i := get ⟨0,V,⟨k,g⟩,fun _ _ z => z⟩
    filter_upwards [t,e] with i y z using y (p i) z
  let s : Series α β u N := ⟨w₀,M,A,Q,m,(a 0).mono fun _ w => w.2.2,b⟩
  obtain ⟨C,t⟩ := s.logarithmic l
  obtain ⟨_,w,r⟩ := (t.and (a C)).exists
  exact w.not_ge r.2.1

theorem hitting (w₀ : α<β) :
    ∃ (C k : ℕ) (V : ℕ → Finset ℕ),0 < C ∧ 0 < k ∧
      ∀ᶠ n in atTop,(V n).card^(k+1) ≤ n^k ∧
        ∀ m : ℕ,C*size n ≤ m → ∀ a q,Good α β n m a q →
          ∃ j ≤ 4*m+4,a j*q j^2∈V n := by
  obtain ⟨N,M,A,Q,f⟩ := encode
  obtain ⟨D,V,⟨k,h⟩,g⟩ := obstruction w₀ N M A Q
  refine ⟨D+1,k+1,V,Nat.succ_pos _,Nat.succ_pos _,?_⟩
  filter_upwards [h,eventually_ge_atTop D,eventually_gt_atTop 0] with n b d p
  refine ⟨SigmaPrefixList.relax (m:=k+1) (k:=k+1+1) p (by omega) b (by omega),?_⟩
  intro m e a q t
  obtain ⟨i,r,s,z⟩ := f n m a q
  by_contra! w
  apply g i
  · rw [ample,r,s]
    exact ⟨d,(Nat.mul_le_mul_right _ (Nat.le_succ _)).trans e,copy t z⟩
  rw [avoids,r,s]
  intro j l
  rw [(z j l).1,(z j l).2]
  exact w j l

#print axioms obstruction
#print axioms hitting
end
end SigmaFourthSeries
