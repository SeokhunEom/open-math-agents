import SigmaCrossTrack

/-! Read any fixed number of consecutive steps on representatives of a two-sided word. -/

namespace SigmaCrossPath
open SigmaCross (SmallChain independent budget scope room)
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
open SigmaTables (exps expansion witness)
open SigmaCorrespondence (Triple)
open SigmaWidePath (Tables suffix indexed select)
open SigmaStateRules (input Form onForm)
open SigmaConvert (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form}
open SigmaCapacity (Window level)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
variable (t : Track d e u N) (v : ℤ)

lemma Track.run (k : ℕ) :
    ∀ᶠ i in u,Chain (N i) k (suffix t.A v i) (suffix t.Q v i) := by
  have h : ∀ᶠ i in u,∀ j∈range (k+1),SmallChain d e (N i)
      (suffix t.A (v+j) i) (suffix t.Q (v+j) i) := by
    rw [eventually_all_finset]
    exact fun j _ => t.chain _
  filter_upwards [h] with i g
  constructor
  · intro j s
    simpa only [suffix,Nat.cast_zero,add_zero] using
      (g j (mem_range.mpr (by omega))).1.1 0 (by decide)
  intro j s
  simpa only [suffix,Nat.cast_zero,add_zero,Nat.cast_add,Nat.cast_one,add_assoc,zero_add] using
    (g j (mem_range.mpr (by omega))).1.2 0 (by decide)

lemma Track.single :
    ∀ᶠ i in u,(t.A v i).Prime ∧ (t.Q v i).Prime ∧
      N i < t.A v i ∧ N i < t.Q v i ∧
      t.A v i*(t.Q v i)^2 ≤ N i^5 ∧ scope d e (N i) (t.A v i) (t.A (v+1) i) := by
  filter_upwards [t.chain v] with i c
  obtain ⟨y,z,_,_,_,a,b,g⟩ := c.1.1 0 (by decide)
  simpa only [suffix,zero_add,Nat.cast_zero,Nat.cast_one,add_zero] using
    And.intro y (And.intro z (And.intro a (And.intro b (And.intro g (c.2 0 (by decide))))))

#print axioms Track.run
#print axioms Track.single
end
end SigmaCrossPath

/-! Each track coordinate has bounded height and no base belongs to the constant field. -/

namespace SigmaCrossPath
open SigmaCross (SmallChain independent budget scope room)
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
open SigmaTables (exps expansion witness)
open SigmaCorrespondence (Triple)
open SigmaWidePath (Tables suffix indexed select)
open SigmaStateRules (input Form onForm)
open SigmaConvert (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form}
open SigmaCapacity (Window level)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
variable (t : Track d e u N) (v : ℤ)

lemma primes {N a q : ℕ} (h : a.Prime ∧ q.Prime ∧ a*q^2≤N^5) :
    a≤N^5 ∧ q≤N^5 := by
  have t := h.1.pos
  have s := h.2.1.pos
  exact ⟨(Nat.le_mul_of_pos_right _ (by positivity)).trans h.2.2,
    (Nat.le_self_pow (by decide : 2≠0) _).trans
      ((Nat.le_mul_of_pos_left _ t).trans h.2.2)⟩

lemma Track.caps :
    ∀ᶠ i in u,t.A v i ≤ N i^5 ∧ t.Q v i ≤ N i^5 :=
  (t.single v).mono fun _ c => primes ⟨c.1,c.2.1,c.2.2.2.2.1⟩

lemma Track.bounded (l : Tendsto N u atTop) (j : Bool) :
    pair u (t.A v) (t.Q v) j∈SigmaTables.bounded l := by
  cases j
  · exact SigmaDouble.nat_small l ((t.caps v).mono fun _ h => h.2)
  exact SigmaDouble.nat_small l ((t.caps v).mono fun _ h => h.1)

lemma Track.nz : variableAt u (t.Q v) ≠0 :=
  SigmaPlace.prime_nz ((t.single v).mono fun _ h => h.2.1)

lemma Track.nonconstant (l : Tendsto N u atTop) : variableAt u (t.Q v)∉constants l := by
  obtain ⟨_,_,f⟩ := t.window (v-1) l
  rw [sub_add_cancel] at f
  exact fun h => SigmaPlace.no_inverse f.prime (f.constant_inv h)

#print axioms Track.caps
#print axioms Track.bounded
#print axioms Track.nz
#print axioms Track.nonconstant
end
end SigmaCrossPath

/-! The cost bound gives a uniform derivative margin at each translated step. -/

namespace SigmaCrossPath
open SigmaCross (SmallChain independent budget scope room)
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
open SigmaTables (exps expansion witness)
open SigmaCorrespondence (Triple)
open SigmaWidePath (Tables suffix indexed select)
open SigmaStateRules (input Form onForm)
open SigmaConvert (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form}
open SigmaCapacity (Window fee level)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
open SigmaLocalization (fractions)
open SigmaPlace (place)
open SigmaTables (ringAt)
open SigmaControlled (Route)
open SigmaLocalization (chart chart_mem)
open SigmaPackBox (Low Fit)

variable (t : Track d e u N) (v : ℤ)

lemma Track.margins (_l : Tendsto N u atTop) :
    margin u N (SigmaCross.gap d e) (t.A v) (t.Q v) (t.Q (v+1)) := by
  rw [SigmaBand.margin]
  filter_upwards [t.chain v] with i s
  simpa only [suffix,Nat.cast_zero,Nat.cast_one,add_zero,rate] using s.logarithm t.width

#print axioms Track.margins
end
end SigmaCrossPath

/-! Any finite choice of coordinates occurs in a fixed bounded interval of indices. -/

namespace SigmaCrossPath
open SigmaCross (SmallChain independent budget scope room)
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
open SigmaTables (exps expansion witness)
open SigmaCorrespondence (Triple)
open SigmaWidePath (Tables suffix indexed select)
open SigmaStateRules (input Form onForm)
open SigmaConvert (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form}
open SigmaCapacity (Window level)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
variable (t : Track d e u N) (v : ℤ)

def pick (t : Track d e u N) (p : ℤ × Bool) (i : ℕ) :=
  if p.2 then t.A p.1 i else t.Q p.1 i

lemma Track.available [Finite I] (g : I → ℤ × Bool) :
    ∃ v : ℤ,∃ k : ℕ,∀ i j,
      SigmaRank.Available k (suffix t.Q v i) (suffix t.A v i) (pick t (g j) i) := by
  obtain ⟨s,b⟩ := (Set.finite_range fun j => (g j).1).bddBelow
  obtain ⟨r,a⟩ := (Set.finite_range fun j => (g j).1).bddAbove
  refine ⟨s,(r-s).toNat,?_⟩
  intro i j
  have y : s≤(g j).1 := b (Set.mem_range_self j)
  have z : (g j).1≤r := a (Set.mem_range_self j)
  refine Or.inr ⟨((g j).1-s).toNat,by omega,?_⟩
  unfold pick suffix
  rw [show s+(((g j).1-s).toNat:ℤ)=(g j).1 by omega]
  split
  · exact .inr (.inl rfl)
  exact .inl rfl

lemma Track.bound [Finite I] (g : I → ℤ × Bool) :
    ∀ᶠ i in u,SigmaLinear.Box (N i^5) (fun j => (pick t (g j) i:ℤ)) := by
  apply eventually_all.mpr
  intro j
  filter_upwards [t.caps (g j).1] with i h
  rw [Int.abs_natCast]
  apply Int.ofNat_le.mpr
  unfold pick
  split
  · exact h.1
  exact h.2

#print axioms Track.available
#print axioms Track.bound
end
end SigmaCrossPath

/-! Products at fixed offsets are comparable in the ultrafilter. -/

namespace SigmaCrossPath
open SigmaCross (SmallChain independent budget scope room)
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
open SigmaTables (exps expansion witness)
open SigmaCorrespondence (Triple)
open SigmaWidePath (Tables suffix indexed select)
open SigmaStateRules (input Form onForm)
open SigmaConvert (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form}
open SigmaCapacity (Window level)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
variable (t : Track d e u N) (v : ℤ)
open SigmaLocalization (fractions)
open SigmaPlace (place)
open SigmaTables (ringAt)
open SigmaControlled (Route)
open SigmaLocalization (chart chart_mem)
open SigmaPackBox (Low Fit)

def Track.value (i : ℕ) := t.A v i*(t.Q v i)^2

lemma Track.across (l : Tendsto N u atTop) (w : ℤ) (e : v ≤ w) :
    ∀ᶠ i in u,t.value v i ≤ t.value w i ∧ t.value w i ≤ 2*t.value v i := by
  let m := (w-v).toNat
  have f : v+(m:ℤ)=w := by dsimp [m];omega
  filter_upwards [l.eventually (eventually_ge_atTop (10*m)),l.eventually (eventually_gt_atTop 0),
    t.run v m] with i a b c
  simpa only [suffix,Nat.cast_zero,add_zero,f,Track.value] using SigmaThick.near b c a

lemma Track.ratio (l : Tendsto N u atTop) (w : ℤ) :
    ∀ᶠ i in u,t.value v i ≤ 2*t.value w i := by
  rcases le_total v w with b|b
  · filter_upwards [t.across v l w b] with i k
    omega
  exact (t.across w l v b).mono fun _ h => h.2

def Track.box (t : Track d e u N) (i : ℕ) := (2*t.value 0 i)/((N i)^2)

lemma Track.bound_box (l : Tendsto N u atTop) : ∀ᶠ i in u,t.box i ≤ N i^5 := by
  filter_upwards [l.eventually (eventually_ge_atTop 2),t.single 0] with i k h
  have p : 0 < N i := by omega
  have v : t.value 0 i ≤ N i^5 := h.2.2.2.2.1
  apply Nat.le_of_mul_le_mul_right _ (pow_pos p 2)
  exact (Nat.div_mul_le_self _ _).trans ((Nat.mul_le_mul (by nlinarith only [k] : 2 ≤ (N i)^2) v).trans
    (by rw [mul_comm]))

#print axioms Track.across
#print axioms Track.ratio
#print axioms Track.bound_box
end
end SigmaCrossPath
