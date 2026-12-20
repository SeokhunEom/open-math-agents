import SigmaCrossCenter

/-! Transfer a common linear recurrence from the first offsets through the first possible exception. -/

namespace SigmaCrossSeries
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
open SigmaCrossPath (Track)
open SigmaCross (scope)
open SigmaWidePath (suffix)
open SigmaTrack (read read_iff atZ Interior word word_suffix size tail failure avoids encode)
open SigmaCorrespondence (Linear)
open SigmaControlled (Both)
open SigmaRecurrence (atStep Follows)
variable {A T : ℕ → ℕ → ℕ} {d e m n j α β : ℕ} {a q r b z M p k : ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v : ℤ}

lemma Series.initial (s : Series α β u N) (l : Tendsto N u atTop) :
    ∃ d : ℕ,∃ c : Fin (d+1) → constants l,∀ k : ℕ,∀ᶠ i in u,ok s c i (s.M i+k) := by
  have h : Interior s.M s.M u := Eventually.of_forall fun _ => ⟨le_rfl,by omega⟩
  obtain ⟨d,c,g⟩ := ((s.track h).structured l).forward
  refine ⟨d,c,fun k => ?_⟩
  simpa only [atZ,←Nat.cast_add,Int.toNat_natCast] using (criterion h _).mp (g k)

theorem Series.recurrence (s : Series α β u N) (l : Tendsto N u atTop) :
    ∃ d : ℕ,∃ c : Fin (d+1) → constants l,∀ᶠ i in u,∀ k < s.M i,ok s c i (s.M i+k) := by
  obtain ⟨d,c,g⟩ := s.initial l
  refine ⟨d,c,?_⟩
  by_contra r
  obtain ⟨p,h,b,w⟩ := failure g r
  have a := ((s.track h).structured l).extend (c:=c) (fun v j => (criterion h v).mpr (w v j))
  have e : ∀ᶠ i in u,ok s c i (p i) := by
    simpa [atZ] using (criterion h 0).mp a
  obtain ⟨_,j,k⟩ := (b.and e).exists
  exact j k

#print axioms Series.initial
#print axioms Series.recurrence
end
end SigmaCrossSeries

/-! The filter of long chains with bounded adjacent cofactor products avoiding all sublinear state lists. -/

namespace SigmaCrossSeries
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
open SigmaCrossPath (Track)
open SigmaCross (scope)
open SigmaWidePath (suffix)
open SigmaTrack (read read_iff atZ Interior word word_suffix size tail failure avoids encode)
open SigmaCorrespondence (Linear)
open SigmaControlled (Both)
open SigmaRecurrence (atStep Follows)
variable {A T : ℕ → ℕ → ℕ} {d e m n j α β : ℕ} {a q r b z M p k : ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v : ℤ}

def ample (α β : ℕ) (N M : ℕ → ℕ) (A Q : ℕ → ℕ → ℕ) (D i : ℕ) :=
  D ≤ N i ∧ D*size (N i) ≤ M i ∧ Good α β (N i) (M i) (A i) (Q i)

lemma join {I : Type} {V W : ℕ → Finset I} (a : RareList V) (b : RareList W) :
    ∃ B : ℕ → Finset I,RareList B ∧ ∀ i,V i ⊆ B i ∧ W i ⊆ B i :=
  ⟨_,a.union b,fun _ => ⟨subset_union_left,subset_union_right⟩⟩

def avoid (N M : ℕ → ℕ) (A Q : ℕ → ℕ → ℕ) : Filter ℕ where
  sets := {Y | ∃ (D : ℕ) (V : ℕ → Finset ℕ),RareList V ∧
    ∀ i,ample α β N M A Q D i → avoids N M A Q V i → i∈Y}
  univ_sets := ⟨0,_,rare_empty,fun _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro Y Z ⟨D,V,h,q⟩ b
    exact ⟨D,V,h,fun i p k => b (q i p k)⟩
  inter_sets := by
    rintro Y Z ⟨D,V,h,q⟩ ⟨E,W,w,t⟩
    obtain ⟨B,g,f⟩ := join h w
    refine ⟨max D E,B,g,?_⟩
    rintro i ⟨m,j,b⟩ k
    exact ⟨q i ⟨le_of_max_le_left m,(Nat.mul_le_mul_right _ (le_max_left ..)).trans j,b⟩
      (fun x e a => k x e ((f _).1 a)),
      t i ⟨le_of_max_le_right m,(Nat.mul_le_mul_right _ (le_max_right ..)).trans j,b⟩
      (fun x e a => k x e ((f _).2 a))⟩

lemma copy {n m : ℕ} {a q b r : ℕ → ℕ} (s : Good α β n m a q)
    (x : ∀ j ≤ 4*m+4,b j=a j ∧ r j=q j) : Good α β n m b r := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j h
    rw [(x j h).1,(x j h).2]
    exact s.1.1 j h
  · intro j h
    rw [(x j h.le).1,(x j h.le).2,(x (j+1) h).1,(x (j+1) h).2]
    exact s.1.2 j h
  intro j h
  rw [(x j h.le).1,(x (j+1) h).1]
  exact s.2 j h

#print axioms avoid
#print axioms copy
end
end SigmaCrossSeries
