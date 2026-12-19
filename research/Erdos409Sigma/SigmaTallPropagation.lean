import SigmaTallIndependence
import SigmaTallGreedy
import SigmaTriInitial

/-! An algebraic field on at most width plus one generators controls every marked transition. -/

namespace SigmaTall
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cubic slope disc nextVal vanish common simple invariant invariant_pos invariant_size
  cast_cubic cast_slope cast_cross cast_next ord_strict unit_of unit_nat fee_bound ld at_fixed next_diff
  ld_div ld_pow diff_cubic diff_disc profit ord_prod select_bound)
open Finset
variable {width : ℕ}
open SigmaTri (cl prior contained zero shared)

section
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a y b : ℕ → (Step width) → ℕ}
variable {L : ℕ → ℕ} {T : Set (U u)}
open SigmaTables (constantField constants)
open SigmaBracketBound (base_iff finite_mem)
open SigmaTables (Broad plain coords)
open SigmaLookup (Small lookup read_mk)
open SigmaPaint (Sparse)
variable {J : Type} {c : ℕ → J} {f : ℕ → (Slot width) → ℕ} {t : ℕ → Sample}
variable {e : Samples u v V f T t}
open SigmaGenericPair (variableAt)
variable {Q A₀ Y B : I → ℕ → ℕ}

structure Series (width : ℕ) (u : Ultrafilter ℕ) (V L r : ℕ → ℕ) (Q A Y B : I → ℕ → ℕ) : Prop where
  low : ∀ᶠ n in u,V n ≤ L (V n)^2
  high : ∀ᶠ n in u,L (V n) ≤ V n
  pos : ∀ᶠ n in u,0 < r n
  cap : ∀ᶠ n in u,r n ≤ L (V n)^width
  cell : ∀ i,∀ᶠ n in u,Cell width (L (V n)) (Q i n) (A i n) (Y i n) (B i n)
  many : Broad u V r

abbrev mark (Q : I → ℕ → ℕ) (g : (Step width) → I) (n : ℕ) (j : (Step width)) := Q (g j) n

lemma Series.select (h : Series width u V L r Q A₀ Y B) (g : (Step width) → I) :
    Pattern u V L r (mark Q g) (mark A₀ g) (mark Y g) (mark B g) :=
  ⟨h.low,h.high,h.pos,h.cap,eventually_all.mpr fun i => h.cell (g i)⟩

abbrev val (u : Ultrafilter ℕ) (Q : I → ℕ → ℕ) := variableAt u ∘ Q
abbrev source (u : Ultrafilter ℕ) (Q A : I → ℕ → ℕ) (j : I) :=
  val u A j * val u Q j^2

lemma Series.fresh (l : Tendsto V u atTop) (h : Series width u V L r Q A₀ Y B) (g : (Step width) → I)
    (p : ∀ i,source u Q A₀ (g i)∈(adjoin (constants l)
        (insert (variableAt u r) ((val u Q ∘ g) '' Set.Iio i))).acl ∧
      val u Q (g i)∉(adjoin (constants l)
        (insert (variableAt u r) ((val u Q ∘ g) '' Set.Iio i))).acl) : False := by
  refine limit_independence l (h.select g) h.many (fun i => mem_acl.mp (p i).1) ?_
  exact ordered (SigmaTri.initial l h.many) (fun i => (p i).2)
end

section
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a y b : ℕ → (Step width) → ℕ}
variable {L : ℕ → ℕ} {T : Set (U u)}
open SigmaTables (constantField constants)
open SigmaBracketBound (base_iff finite_mem)
open SigmaTables (Broad plain coords)
open SigmaLookup (Small lookup read_mk)
open SigmaPaint (Sparse)
variable {J : Type} {c : ℕ → J} {f : ℕ → (Slot width) → ℕ} {t : ℕ → Sample}
variable {e : Samples u v V f T t}
open SigmaGenericPair (variableAt)
variable {Q A₀ Y B : I → ℕ → ℕ}

abbrev field (l : Tendsto V u atTop) (T : Set (U u)) := (adjoin (constants l) T).acl

theorem Series.saturated (l : Tendsto V u atTop) (h : Series width u V L r Q A₀ Y B) :
    ∃ T : Set (U u),T.Finite ∧ T ⊆ insert (variableAt u r) (Set.range (val u Q)) ∧
      variableAt u r∈T ∧ T.ncard ≤ (width+1) ∧
      ∀ j,source u Q A₀ j∈field l T → val u Q j∈field l T := by
  by_contra z
  push Not at z
  obtain ⟨g,hg⟩ := choose_steps (K:=constants l) (r:=variableAt u r)
    (q:=val u Q) (X:=source u Q A₀) z
  exact h.fresh l g hg

lemma Series.root (h : Series width u V L r Q A₀ Y B) (j) : val u Q j ≠ 0 :=
  mk_ne_zero.mpr ((h.cell j).mono fun _ w => Nat.cast_ne_zero.mpr w.px.ne_zero)

lemma Series.both (l : Tendsto V u atTop) (h : Series width u V L r Q A₀ Y B)
    {T : Set (U u)} {j : I} (w : source u Q A₀ j∈field l T) (e : val u Q j∈field l T) :
    val u A₀ j ∈ field l T := by
  rw [←mul_div_cancel_right₀ (val u A₀ j) (pow_ne_zero 2 (h.root j))]
  exact (field l T).div_mem w (by rw [pow_two]; exact (field l T).mul_mem e e)
end

section
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a y b : ℕ → (Step width) → ℕ}
variable {L : ℕ → ℕ} {T : Set (U u)}
open SigmaTables (constantField constants)
open SigmaBracketBound (base_iff finite_mem)
open SigmaTables (Broad plain coords)
open SigmaLookup (Small lookup read_mk)
open SigmaPaint (Sparse)
variable {J : Type} {c : ℕ → J} {f : ℕ → (Slot width) → ℕ} {t : ℕ → Sample}
variable {e : Samples u v V f T t}
open SigmaGenericPair (variableAt)
variable {Q A₀ Y B : I → ℕ → ℕ}

lemma Series.eq (h : Series width u V L r Q A₀ Y B) (j) :
    source u Y B j=nextVal (val u Q j) (val u A₀ j) := by
  have o : SigmaUltralog.N u (fun _ => 1)=1 := by
    unfold SigmaUltralog.N
    simp only [Nat.cast_one]
    exact map_one (liftQ u)
  change SigmaUltralog.N u (B j) * SigmaUltralog.N u (Y j)^2 =
    nextVal (SigmaUltralog.N u (Q j)) (SigmaUltralog.N u (A₀ j))
  have t : ∀ᶠ n in u,B j n*Y j n^2=nextVal (Q j n) (A₀ j n) :=
    (h.cell j).mono fun _ w => w.eq
  rw [←SigmaRank.eval_state,SigmaUltralog.N_eq t]
  simp only [nextVal,sq,N_mul,N_add,o]

structure Closed (width : ℕ) (l : Tendsto V u atTop) (r : ℕ → ℕ) (Q A Y B : I → ℕ → ℕ) (T : Set (U u)) :
    Prop where
  finite : T.Finite
  sub : T ⊆ insert (variableAt u r) (Set.range (val u Q))
  count : T.ncard ≤ (width+1)
  initial : variableAt u r ∈ field l T
  step : ∀ j,source u Q A j∈field l T → val u Q j∈field l T ∧
    val u A j∈field l T ∧ source u Y B j∈field l T

theorem Series.closed (l : Tendsto V u atTop) (h : Series width u V L r Q A₀ Y B) :
    ∃ T,Closed width l r Q A₀ Y B T := by
  obtain ⟨T,t,s,e,c,w⟩ := h.saturated l
  refine ⟨T,t,s,c,le_acl _ (subset_adjoin _ _ e),?_⟩
  intro j m
  have q := w j m
  have a := h.both l m q
  refine ⟨q,a,?_⟩
  rw [h.eq j]
  unfold nextVal
  simp only [sq]
  exact add_mem (add_mem (mul_mem a (add_mem (add_mem (mul_mem q q) q)
    (one_mem _))) (mul_mem q q)) q
end

#print axioms Series.fresh
#print axioms Series.saturated
#print axioms Series.closed
end
end SigmaTall
