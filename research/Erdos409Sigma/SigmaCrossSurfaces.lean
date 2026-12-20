import SigmaCrossTrack

/-! All positions in all broad products satisfy one of a fixed number of lifted surfaces. -/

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

lemma Track.surfaces (t : Track d e u N) (l : Tendsto N u atTop) :
    ∃ (m : ℕ) (w : Fin m → Triple (Tables l)),∀ i : ℤ,∃ j,w j ≠ 0 ∧
      aeval ![variableAt u (t.A i),variableAt u (t.Q i),variableAt u (t.Q (i+1))] (w j)=0 := by
  obtain ⟨k,b,m,_,_,h⟩ := SigmaFlatCover.uniform (m:=2) (D:=e) (by decide) (by have := t.width;omega)
  let R (n : ℕ) (E : Finset ℕ) (V : Finset Form) :=
    ∀ a q,SmallChain d e n a q → a 0*q 0^2∈E ∨ ∃ p∈V,onForm b p (a 0) (q 0) (q 1)
  have s : ∀ᶠ n in atTop,∃ E : Finset ℕ,∃ V : Finset Form,
      E.card^(k+1)≤n^k ∧ V.card ≤ m ∧ R n E V := by
    filter_upwards [h,eventually_ge_atTop 256] with n v j
    obtain ⟨E,V,y,z,f,g⟩ := v
    refine ⟨E,V,y.le,z,?_⟩
    intro a q i
    rcases g a q i.two (i.margin t.width j) with v|⟨p,h,w⟩
    · exact .inl v
    rw [SigmaStateRules.entries_eq] at w
    exact .inr ⟨p,h,(f p h).2,(f p h).1,w⟩
  obtain ⟨E,w,y,g⟩ := select R s
  refine ⟨m,fun j => transform (Tables l) (SigmaWide.lift l (w j) b),?_⟩
  intro i
  have k : ∀ᶠ n in u,∃ j,onForm b (w j (N n)) (t.A i n) (t.Q i n) (t.Q (i+1) n) := by
    filter_upwards [l.eventually g,t.chain i,t.broad i k E y] with n a f z
    obtain ⟨V,v,r⟩ := a
    have a := v _ _ f
    simp only [suffix,Nat.cast_zero,Nat.cast_one,add_zero] at a
    obtain ⟨p,b,h⟩ := a.resolve_left z
    obtain ⟨j,c⟩ := r p b
    exact ⟨j,c.symm ▸ h⟩
  obtain ⟨j,g⟩ := Ultrafilter.eventually_exists_iff.mp k
  exact ⟨j,SigmaWide.vanish l g⟩

#print axioms Track.surfaces
end
end SigmaCrossPath

/-! Every prime pair on the track generates the same relative algebraic closure. -/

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

abbrev Track.surface (l : Tendsto N u atTop) := SigmaSharp.belongs l (t.A v) (t.Q v)

lemma Track.independent (l : Tendsto N u atTop) :
    AlgebraicIndependent (constants l) (SigmaGenericPair.pair u (t.A v) (t.Q v)) := by
  exact SigmaTables.original (t.generic v l)

lemma Track.exchange (l : Tendsto N u atTop) :
    t.surface (v+1) l=t.surface v l := by
  obtain ⟨_,_,h⟩ := t.window v l
  apply SigmaSurfaceRank.exchange (t.independent (v+1) l)
  intro i
  cases i
  · exact h.next
  exact h.output

lemma Track.same (l : Tendsto N u atTop) (w : ℤ) (a : v ≤ w) :
    t.surface w l=t.surface v l := by
  have h (k : ℕ) : t.surface (v+k) l=t.surface v l := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,←add_assoc,t.exchange _ l,ih]
  simpa only [show v+((w-v).toNat : ℤ)=w by omega] using h (w-v).toNat

lemma Track.equal (l : Tendsto N u atTop) (w : ℤ) :
    t.surface w l=t.surface v l := by
  rcases le_total v w with b|b
  · exact t.same v l w b
  exact (t.same w l v b).symm

lemma Track.inside (l : Tendsto N u atTop) (w : ℤ) (j : Bool) :
    pair u (t.A w) (t.Q w) j∈t.surface v l := by
  rw [←t.equal v l w]
  exact SigmaSharp.source_mem l _ _ j

lemma Track.free (l : Tendsto N u atTop) :
    AlgebraicIndependent (Tables l) (pair u (t.A v) (t.Q v)) := by
  obtain ⟨_,_,e⟩ := t.window v l
  exact e.free

#print axioms Track.independent
#print axioms Track.exchange
#print axioms Track.equal
#print axioms Track.inside
#print axioms Track.free
end
end SigmaCrossPath

/-! Relative algebraic dependence survives enlargement to the full field of tables. -/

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

lemma enlarge {x : U u} (m : x∈belongs l a q) :
    x∈(adjoin (Tables l) (Set.range (pair u a q))).acl := by
  let B := (Tables l).toIntermediateField (K:=constants l)
    (fun t => SigmaTables.plain_le l plain t.2)
  let H := adjoin B (Set.range (pair u a q))
  let G := SigmaTables.Surface l (pair u a q)
  have h : G ≤ H.restrictScalars (constants l) := by
    apply adjoin_le_iff.mpr
    intro x e
    exact subset_adjoin B _ e
  let f : G →+* H := (inclusion h).toRingHom
  let e : Algebra G H := f.toAlgebra
  have t : IsScalarTower G H (U u) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have r : IsAlgebraic H x := (mem_acl.mp m).tower_top H
  exact mem_acl.mpr r

abbrev Track.table (l : Tendsto N u atTop) :=
  (adjoin (Tables l) (Set.range (pair u (t.A v) (t.Q v)))).acl

lemma Track.common (l : Tendsto N u atTop) (w : ℤ) :
    t.table w l=t.table v l :=
  SigmaSurfaceRank.exchange (t.free w l) (fun i => enlarge (t.inside v l w i))

#print axioms enlarge
#print axioms Track.common
end
end SigmaCrossPath
