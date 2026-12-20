import SigmaCrossCover

/-! Bound the central length by a constant times the logarithm using the recurrence over the rationals. -/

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

lemma limit {C : ℕ} (s : Series α β u N) {i : ℕ} (h : Good α β (N i) (s.M i) (s.A i) (s.Q i))
    (t : d ≤ s.M i) (v : C ≤ N i) (f : ∀ k < s.M i,ok s c i (s.M i+k))
    (b : ∀ (L : ℕ) (a q : ℕ → ℕ) (c b : Fin (d+1) → ℚ),
      (∀ j ≤ L+d,a j ≤ N i^5 ∧ q j ≤ N i^5) →
      (∀ j ≤ L,(a j).Prime ∧ (q j).Prime ∧ C < a j ∧ C < q j) →
      (∀ j < L,a (j+1)*q (j+1)^2+1=(a j+1)*(q j^2+q j+1)) →
      Follows c a L → Follows b q L → L < C*size (N i)) :
    s.M i < C*size (N i) := by
  apply b _ (tail (s.A i) (s.M i)) (tail (s.Q i) (s.M i)) (read c i) (read c i)
  · intro j z
    obtain ⟨e,g,_,_,_,_,_,w⟩ := h.1.1 (s.M i+j) (by omega)
    exact ⟨(Nat.le_mul_of_pos_right _ (pow_pos g.pos _)).trans w,
      (Nat.le_self_pow (by decide : 2≠0) _).trans ((Nat.le_mul_of_pos_left _ e.pos).trans w)⟩
  · intro j z
    obtain ⟨e,g,_,_,_,a,q,_⟩ := h.1.1 (s.M i+j) (by omega)
    exact ⟨e,g,v.trans_lt a,v.trans_lt q⟩
  · intro j z
    simp only [tail,←add_assoc]
    exact h.1.2 _ (by omega)
  · intro j z
    simpa only [tail,atStep,←add_assoc] using (f j z).1
  intro j z
  simpa only [tail,atStep,←add_assoc] using (f j z).2

theorem Series.logarithmic (s : Series α β u N) (l : Tendsto N u atTop) :
    ∃ C : ℕ,∀ᶠ i in u,s.M i < C * size (N i) := by
  obtain ⟨d,c,h⟩ := s.recurrence l
  obtain ⟨C,_,a⟩ := SigmaRecurrence.logarithmic d
  have b : Tendsto (fun i => N i^5) u atTop :=
    tendsto_atTop_mono (fun i => Nat.le_self_pow (by decide : 5≠0) (N i)) l
  refine ⟨C,?_⟩
  filter_upwards [s.good,s.long.eventually (eventually_ge_atTop d),
    l.eventually (eventually_ge_atTop C),h,b.eventually a] with i k g e t r
  exact limit s k g e t r

#print axioms limit
#print axioms Series.logarithmic
end
end SigmaCrossSeries

/-! One sublinear set meets every logarithmically long chain with the adjacent cofactor bound. -/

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
end SigmaCrossSeries
