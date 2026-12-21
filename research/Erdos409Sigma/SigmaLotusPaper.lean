import SigmaLilacPaper
import SigmaPinRank
import SigmaRouteField
import SigmaBoxSpan

/-! A finite linear span for all varying divisors at all fixed shifts. -/

/-! Enlarging to table constants preserves containment in the relative algebraic closure. -/

namespace SigmaLotus
noncomputable section
open Finset Filter SigmaDense SigmaVojta.Orbit
open scoped Classical
open SigmaGaps (first pos)
open SigmaTables (Broad)
variable {u : Ultrafilter ℕ} {M H K J x p : ℕ → ℕ}
open SigmaTables (plain)
open SigmaLookup (Small)
open SigmaRange (Dash)
variable {m : ℕ → ℕ}
open SigmaSail (Returns)
open SigmaMyrtle (Starts key)
open SigmaQuota (Cells)
open SigmaOrchid (Marked)
open SigmaSail (states Interior)

open SigmaTrio (Distinct)
open SigmaPoplar (Split)
open SigmaVojta
open SigmaLookup (Base)
open SigmaTri (cl)
open SigmaSail (All)
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaLookup (rate_top)
open SigmaUltralog
open SigmaTables (constants)
open SigmaTri (field)
open SigmaRoute (power)
open SigmaBox (locus Natural)
open SigmaLilac (SpanBound Batch Separate)
open IntermediateField
variable {l : Tendsto M u atTop} {R T W : Set (U u)} {d k n : ℕ}
variable {V : ℕ → ℕ → ℕ}

lemma extension (l : Tendsto M u atTop) (T : Set (U u)) :
    (cl ((Base l : Set (U u)) ∪ T) : Set (U u)) ⊆ field l T := by
  let C := (constants l).toIntermediateField
    (fun _ : ℚ => SubfieldClass.ratCast_mem _ _)
  have e : adjoin ℚ ((Base l : Set (U u)) ∪ T) ≤ adjoin ℚ ((C : Set (U u)) ∪ T) :=
    adjoin.mono _ _ _ (Set.union_subset_union (show (Base l : Set (U u)) ⊆ C from SigmaTables.initial l) (Set.Subset.refl T))
  intro x hx
  have m : x∈(adjoin ℚ ((C : Set (U u)) ∪ T)).acl := acl_mono e hx
  exact mem_acl.mpr (SigmaBracketBound.base_iff.mpr (mem_acl.mp m) :
    IsAlgebraic (adjoin C T) x)

#print axioms extension
end
end SigmaLotus

/-! Obtain a finite dimensional span for all polynomially bounded integers in a finite-rank field. -/

namespace SigmaLotus
noncomputable section
open Finset Filter SigmaDense SigmaVojta.Orbit
open scoped Classical
open SigmaGaps (first pos)
open SigmaTables (Broad)
variable {u : Ultrafilter ℕ} {M H K J x p : ℕ → ℕ}
open SigmaTables (plain)
open SigmaLookup (Small)
open SigmaRange (Dash)
variable {m : ℕ → ℕ}
open SigmaSail (Returns)
open SigmaMyrtle (Starts key)
open SigmaQuota (Cells)
open SigmaOrchid (Marked)
open SigmaSail (states Interior)

open SigmaTrio (Distinct)
open SigmaPoplar (Split)
open SigmaVojta
open SigmaLookup (Base)
open SigmaTri (cl)
open SigmaSail (All)
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaLookup (rate_top)
open SigmaUltralog
open SigmaTables (constants)
open SigmaTri (field)
open SigmaRoute (power)
open SigmaBox (locus Natural)
open SigmaLilac (SpanBound Batch Separate)
open IntermediateField
variable {l : Tendsto M u atTop} {R T W : Set (U u)} {d k n : ℕ}
variable {V : ℕ → ℕ → ℕ}

def Narrow (l : Tendsto M u atTop) (W : Set (U u)) :=
  FiniteDimensional (constants l) (Submodule.span (constants l) W)

theorem integral (l : Tendsto M u atTop) (p : 0< d)
    (t : T.Finite) (a : W⊆(cl ((Base l : Set (U u))∪T) : Set (U u)))
    (b : ∀ x∈W,Natural u (power d M) x) : Narrow l W := by
  obtain ⟨R,r,f,h⟩ := SigmaHarbor.prune t a
  let v := SigmaRoute.top p l
  have j : ∀ x∈R,Natural u (power d M) x := fun x e => b x (f e)
  obtain ⟨k,g⟩ := SigmaPin.robust v r j
  have i : W⊆locus v R :=
    fun x e => ⟨(SigmaRoute.field_power p l).mpr (extension l R (h e)),b x e⟩
  have := SigmaBox.finite_locus v r j (SigmaPin.preserve g)
  have w : Narrow v W := Submodule.finiteDimensional_of_le
    (Submodule.span_mono (R:=constants v) i)
  let P := fun L : Subfield (U u) => FiniteDimensional L (Submodule.span L W)
  exact Eq.mp (congrArg P (SigmaRoute.constants_power p l)) w

def bounded (l : Tendsto M u atTop) (T : Set (U u)) (d : ℕ) :=
  {x : U u | x∈cl ((Base l : Set (U u))∪T) ∧ Natural u (power d M) x}

lemma narrow (l : Tendsto M u atTop) (t : T.Finite) (p : 0< d) :
    Narrow l (bounded l T d) :=
  integral l p t (fun _ e => e.1) (fun _ e => e.2)

#print axioms Narrow
#print axioms integral
#print axioms bounded
#print axioms narrow
end
end SigmaLotus

/-! All varying divisors at all fixed offsets have finite linear dimension over the table constants. -/

namespace SigmaLotus
noncomputable section
open Finset Filter SigmaDense SigmaVojta.Orbit
open scoped Classical
open SigmaGaps (first pos)
open SigmaTables (Broad)
variable {u : Ultrafilter ℕ} {M H K J x p : ℕ → ℕ}
open SigmaTables (plain)
open SigmaLookup (Small)
open SigmaRange (Dash)
variable {m : ℕ → ℕ}
open SigmaSail (Returns)
open SigmaMyrtle (Starts key)
open SigmaQuota (Cells)
open SigmaOrchid (Marked)
open SigmaSail (states Interior)

open SigmaTrio (Distinct)
open SigmaPoplar (Split)
open SigmaVojta
open SigmaLookup (Base)
open SigmaTri (cl)
open SigmaSail (All)
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaLookup (rate_top)
open SigmaUltralog
open SigmaTables (constants)
open SigmaTri (field)
open SigmaRoute (power)
open SigmaBox (locus Natural)
open SigmaLilac (SpanBound Batch Separate)
open IntermediateField
variable {l : Tendsto M u atTop} {R T W : Set (U u)} {d k n : ℕ}
variable {V : ℕ → ℕ → ℕ}

def Divisors (u : Ultrafilter ℕ) (V : ℕ → ℕ → ℕ) :=
  {z : U u | ∃ (j : ℕ) (a : ℕ → ℕ),N u a=z ∧ ∀ᶠ i in u,a i ∣ V j i}

theorem divisors (l : Tendsto M u atTop) (g : SpanBound l n V)
    (h : ∀ j,∀ᶠ i in u,0< V j i ∧ V j i≤ M i^d) :
    Narrow l (Divisors u V) := by
  obtain ⟨T,_,_,t⟩ := g
  refine integral l (Nat.succ_pos d) T.finite_toSet ?_ ?_
  · rintro _ ⟨j,a,rfl,m⟩
    exact t j a m
  rintro _ ⟨j,a,rfl,m⟩
  refine ⟨a,?_,rfl⟩
  filter_upwards [l.eventually (eventually_gt_atTop 0),m,h j] with i b e v
  refine (Nat.le_of_dvd v.1 e).trans (v.2.trans ?_)
  rw [power,←pow_mul]
  exact Nat.pow_le_pow_right b (by omega)

theorem shifts (s : Batch u x M H K p) (miss : ∀ i,¬Squarefree (x i))
    (v : Interior u H m) (e : Separate u M (fun i => p i+m i)) :
    Narrow s.top (Divisors u (states x p m)) := by
  obtain ⟨_,r⟩ := s.recover miss
  apply divisors s.top (r _ v e) (d:=7)
  intro j
  filter_upwards [s.runs,v j] with i g h
  exact ⟨lt_trans zero_lt_one (s.chain.gt _),g.cap _ (by omega)⟩

theorem initial (s : Batch u x M H K p) (miss : ∀ i,¬Squarefree (x i)) :
    Narrow s.top (Divisors u (fun j i => x (p i+j))) := by
  obtain ⟨_,r⟩ := s.base miss
  apply divisors s.top r (d:=7)
  intro j
  filter_upwards [s.runs,s.long.eventually (eventually_ge_atTop j)] with i g h
  exact ⟨lt_trans zero_lt_one (s.chain.gt _),g.cap _ (by omega)⟩

#print axioms Divisors
#print axioms divisors
#print axioms shifts
#print axioms initial
end
end SigmaLotus
