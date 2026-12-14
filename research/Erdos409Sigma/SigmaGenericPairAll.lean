import SigmaLookupAll
import SigmaSlabAll

/-! A common integer denominator converts an arbitrary finite rational relation to an integral relation. -/

namespace SigmaGenericPair
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaLookup
open SigmaSkew (Two)
open SigmaMoving (OnCurve monoValue)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {J I : Type} {c : ℕ → J}
variable {k n : ℕ} {q a : ℕ → ℕ} {l : Tendsto N u atTop}

theorem clear [Fintype I] (w : I → ℚ) :
    ∃ (d : ℕ) (b : I → ℤ), d≠0 ∧ ∀ i, (b i:ℚ) = (d:ℚ)*w i := by
  let d := ∏ t,(w t).den
  have e (i : I) : (w i).den ∣ d :=
    dvd_prod_of_mem (fun t => (w t).den) (mem_univ i)
  choose t h using e
  refine ⟨d,fun i => (t i:ℤ)*(w i).num,
    prod_ne_zero_iff.mpr fun i _ => (w i).den_nz,fun i => ?_⟩
  rw [Int.cast_mul,Int.cast_natCast,←Rat.den_mul_eq_num, h i,Nat.cast_mul]
  ring

def atPoint (w : Fin n × Fin n → ℚ) (z : ℕ × ℕ) :=
  ∑ t,(monoValue z t:ℚ)*w t

lemma to_curve {w : Fin n × Fin n → ℚ} (nw : w≠0) {A : Finset (ℕ × ℕ)}
    (h : ∀ z∈A,atPoint w z=0) : OnCurve n A := by
  obtain ⟨d,b,nd,e⟩ := clear w
  refine ⟨b,?_,fun z hz => ?_⟩
  · intro a
    apply nw
    funext i
    have u := e i
    rw [a,Pi.zero_apply,Int.cast_zero] at u
    exact (mul_eq_zero.mp u.symm).resolve_left (by exact_mod_cast nd)
  rw [SigmaMoving.value_eq]
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_sum,Int.cast_zero]
  refine Eq.trans ?_ ((congrArg (fun y => (d:ℚ)*y) (h z hz)).trans (mul_zero _))
  unfold atPoint
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Int.cast_mul,e];ring

#print axioms clear
#print axioms to_curve
end
end SigmaGenericPair

/-! The label and a further subpower choice together still have a short list of possible outputs. -/

namespace SigmaGenericPair
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaLookup
open SigmaSkew (Two)
open SigmaMoving (OnCurve monoValue)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {J I : Type} {c : ℕ → J}
variable {k n : ℕ} {q a : ℕ → ℕ} {l : Tendsto N u atTop}

lemma combine (h : Short 100 u N c) {x : ℕ → I} (b : Small u N c x) :
    Short 50 u N x := by
  obtain ⟨C,f,s⟩ := h
  obtain ⟨B,g,t⟩ := b 100
  refine ⟨fun m => (C m).biUnion (B m),?_,?_⟩
  · filter_upwards [f,g] with m e r
    rcases (C m).eq_empty_or_nonempty with y|y
    · simp [y]
    obtain ⟨j,_,w⟩ := (C m).exists_max_image (fun i => (B m i).card) y
    have u1 := card_biUnion_le_card_mul (C m) (B m) (B m j).card w
    apply (Nat.pow_le_pow_left u1 50).trans
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (Nat.zero_le _)
    rw [←pow_mul,mul_pow,pow_two m]
    exact Nat.mul_le_mul e (r j)
  filter_upwards [s,t] with i a d using mem_biUnion.mpr ⟨c i,a,d⟩

#print axioms combine
end
end SigmaGenericPair

/-! A diffuse family of balanced prime pairs avoids any moving nonzero equation from a short label. -/

namespace SigmaGenericPair
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaLookup
open SigmaSkew (Two)
open SigmaMoving (OnCurve monoValue)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {J I : Type} {c : ℕ → J}
variable {k n : ℕ} {q a : ℕ → ℕ} {l : Tendsto N u atTop}

def Balanced (m : ℕ) (z : ℕ × ℕ) :=
  z.1^3≤ m^5 ∧ z.2^3≤ m^5 ∧ Two m z

def Diffuse (u : Ultrafilter ℕ) (N q a : ℕ → ℕ) : Prop :=
  ∀ A : ℕ → Finset (ℕ × ℕ), (∀ᶠ m in atTop,(A m).card^50≤ m^49) →
    ∀ᶠ i in u, (q i,a i) ∉ A (N i)

def pieces (m : ℕ) (w : Fin n × Fin n → ℚ) : Finset (ℕ × ℕ) :=
  (range (m^2+1) ×ˢ range (m^3+1)).filter
    (fun z => w≠0 ∧ atPoint w z=0 ∧ Balanced m z)

lemma count (n : ℕ) :
    ∀ᶠ m in atTop,∀ w : Fin n × Fin n → ℚ,(pieces m w).card^25≤ m^24 := by
  filter_upwards [SigmaSlab.pair_bound n] with m h
  intro w
  by_cases y : w=0
  · simp [pieces,y]
  exact h _ (to_curve y (fun _ p => (mem_filter.mp p).2.2.1))
    (fun _ p => (mem_filter.mp p).2.2.2)

theorem avoid (d : Diffuse u N q a) (b : ∀ᶠ i in u,Balanced (N i) (q i,a i))
    {w : ℕ → Fin n × Fin n → ℚ} (s : Short 50 u N w)
    (nw : ∀ᶠ i in u,w i≠0) : ∀ᶠ i in u,atPoint (w i) (q i,a i)≠0 := by
  obtain ⟨C,h,v⟩ := s
  have rare : ∀ᶠ m in atTop, ((C m).biUnion (pieces m)).card^50≤ m^49 := by
    filter_upwards [h,count n] with m f g
    exact SigmaSlab.union_count f (fun i _ => g i)
  filter_upwards [b,v,nw,d _ rare] with i bi vi ni di
  intro e
  exact di (mem_biUnion.mpr ⟨_,vi,mem_filter.mpr ⟨bi.2.2.mem_grid,ni,e,bi⟩⟩)

#print axioms count
#print axioms avoid
end
end SigmaGenericPair

/-! Evaluate a finite array of monomials before or after taking representatives in the rational ultrafield. -/

namespace SigmaGenericPair
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaLookup
open SigmaSkew (Two)
open SigmaMoving (OnCurve monoValue)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {J I : Type} {c : ℕ → J}
variable {k n : ℕ} {q a : ℕ → ℕ} {l : Tendsto N u atTop}

def variableAt (u : Ultrafilter ℕ) (q : ℕ → ℕ) := liftQ u (fun i => (q i:ℚ))

def column (u : Ultrafilter ℕ) (q a : ℕ → ℕ) (t : Fin n × Fin n) : U u :=
  variableAt u q ^ t.1.val * variableAt u a ^ t.2.val

lemma column_lift (u : Ultrafilter ℕ) (q a : ℕ → ℕ) (t : Fin n × Fin n) :
    column u q a t=liftQ u (fun i => (monoValue (q i,a i) t:ℚ)) := by
  rw [column,variableAt,variableAt,←map_pow,←map_pow,←map_mul]
  apply congrArg
  funext i
  simp only [Pi.mul_apply,Pi.pow_apply,monoValue,Int.cast_mul,Int.cast_pow,Int.cast_natCast]

lemma evaluate (v : Fin n × Fin n → lookup l c) (q a : ℕ → ℕ) :
    ∑ t,v t • column u q a t =
    liftQ u (fun i => atPoint (fun t => (v t : U u).rep i) (q i,a i)) := by
  have aux (t) : v t • column u q a t =
      liftQ u ((fun i => (monoValue (q i,a i) t:ℚ)) * (v t : U u).rep) := by
    rw [map_mul,←column_lift,show liftQ u (v t : U u).rep=(v t : U u) from mk_rep _,mul_comm]
    rfl
  simp_rw [aux]
  rw [←map_sum]
  apply congrArg
  funext i
  rw [Finset.sum_apply]
  rfl

#print axioms column_lift
#print axioms evaluate
end
end SigmaGenericPair

/-! Every fixed rectangle of monomials remains independent over the lookup field. -/

namespace SigmaGenericPair
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaLookup
open SigmaSkew (Two)
open SigmaMoving (OnCurve monoValue)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {J I : Type} {c : ℕ → J}
variable {k n : ℕ} {q a : ℕ → ℕ} {l : Tendsto N u atTop}

theorem columns (l : Tendsto N u atTop) (d : Diffuse u N q a)
    (b : ∀ᶠ i in u,Balanced (N i) (q i,a i)) (s : Short 100 u N c) (n : ℕ) :
    LinearIndependent (lookup l c) (column (n := n) u q a) := by
  rw [Fintype.linearIndependent_iff]
  intro v e t
  by_contra h
  have ne : (v t : U u)≠0 := fun eq => h (Subtype.ext eq)
  let w := fun i j => (v j : U u).rep i
  have sm : Small u N c w := tuple (fun j => mem_lookup.mp (v j).property)
  have nw : ∀ᶠ i in u,w i≠0 := by
    have hv : liftQ u (v t : U u).rep≠0 := by rwa [liftQ,mk_rep]
    filter_upwards [mk_ne_zero.mp hv] with i hi
    exact fun he => hi (congrFun he t)
  apply (mk_ne_zero.mpr (avoid d b (combine s sm) nw))
  exact (evaluate v q a).symm.trans e

#print axioms columns
end
end SigmaGenericPair

/-! Balanced pairs avoiding every prescribed small family of exceptions have independent coordinates, even after fixing the label. -/

namespace SigmaGenericPair
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaLookup
open SigmaSkew (Two)
open SigmaMoving (OnCurve monoValue)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {J I : Type} {c : ℕ → J}
variable {k n : ℕ} {q a : ℕ → ℕ} {l : Tendsto N u atTop}

def pair (u : Ultrafilter ℕ) (q a : ℕ → ℕ) (b : Bool) : U u :=
  if b then variableAt u q else variableAt u a

theorem generic (l : Tendsto N u atTop) (d : Diffuse u N q a)
    (b : ∀ᶠ i in u,Balanced (N i) (q i,a i)) :
    Generic l 100 (pair u q a) := by
  intro J c s
  rw [IntermediateField.ai_iff_li_monomials,linearIndependent_iff_finset_linearIndependent]
  intro t
  let n := t.sup (fun e => max (e true) (e false))+1
  have lt (e : t) : max (e.val true) (e.val false)< n :=
    Nat.lt_succ_of_le (le_sup (f := fun w => max (w true) (w false)) e.property)
  let f : t → Fin n × Fin n := fun e =>
    (⟨e.val true,lt_of_le_of_lt (le_max_left ..) (lt e)⟩,
     ⟨e.val false,lt_of_le_of_lt (le_max_right ..) (lt e)⟩)
  have inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    ext i
    cases i
    · exact congrArg (fun z : Fin n × Fin n => z.2.val) h
    · exact congrArg (fun z : Fin n × Fin n => z.1.val) h
  convert (columns l d b s n).comp f inj using 1
  funext m
  rw [Function.comp_apply,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_bool]
  rfl

#print axioms generic
end
end SigmaGenericPair
