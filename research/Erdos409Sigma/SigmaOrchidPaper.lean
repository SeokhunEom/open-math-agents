import SigmaJasminePaper
import SigmaHarborSuccessor
import SigmaReefDichotomy
import SigmaWakeClosed
import SigmaSailDivisors
import SigmaHarborSpace
import SigmaSequenceSeed

/-! Finitely many additional generators support all the sampled splits. -/

/-! Keep only moves which pay a fixed price or immediately enable a full payment. -/

namespace SigmaOrchid
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaReef (Credit Full Extra Triples Single Double)
open IntermediateField hiding normal
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaCargo (Pair normal normal_swap one)
open SigmaQuota (Cells)
open SigmaContact (G output)
open SigmaQuota (Uniform Row NewAxis)
open SigmaSequence (Fuel desk stage)

variable {C B : ℝ} {S : Set (U u)}
open SigmaHarbor (next_desk)
open SigmaMyrtle (Starts sum_credit)
open Finset

structure Step (l : Tendsto M u atTop) (ε : ℝ) (E : IntermediateField ℚ (U u))
    (z : U u) (p : ℝ) : Prop where
  pay : Credit l E z p
  priority : Full l E → p=1
  pair : p<ε → Full l (E.adjoinSet {z})

def End (l : Tendsto M u atTop) (ε : ℝ) (E : IntermediateField ℚ (U u)) :=
  ¬∃ z p,Step l ε E z p

lemma End.full (h : End l ε E) (t : ε≤1) : ¬Full l E := by
  rintro ⟨v,p⟩
  exact h ⟨v,1,p,fun _ => rfl,fun j => (t.not_gt j).elim⟩

lemma End.extra (h : End l ε E) (t : ε≤1) : ¬Extra l E := by
  rintro ⟨v,p,j⟩
  exact h ⟨v,0,p,fun f => (h.full t f).elim,fun _ => j⟩

lemma End.quiet (h : End l ε E) (t : ε≤1) (p : Credit l E z ε) : False :=
  h ⟨z,ε,p,fun f => (h.full t f).elim,fun j => (lt_irrefl ε j).elim⟩

#print axioms End
#print axioms End.full
#print axioms End.extra
#print axioms End.quiet
end
end SigmaOrchid

/-! Follow the available steps on an arbitrary well order, stopping at any terminal field. -/

namespace SigmaOrchid
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaReef (Credit Full Extra Triples Single Double)
open IntermediateField hiding normal
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaCargo (Pair normal normal_swap one)
open SigmaQuota (Cells)
open SigmaContact (G output)
open SigmaQuota (Uniform Row NewAxis)
open SigmaSequence (Fuel desk stage)

variable {C B : ℝ} {S : Set (U u)}
open SigmaHarbor (next_desk)
open SigmaMyrtle (Starts sum_credit)
open Finset

abbrev FieldAt (u : Ultrafilter ℕ) := IntermediateField ℚ (U u)

lemma selector (l : Tendsto M u atTop) (C : ℝ) :
    ∃ g : FieldAt u → U u × ℝ,∀ E,End l C E ∨ Step l C E (g E).1 (g E).2 := by
  have e (E : FieldAt u) : ∃ t : U u × ℝ,End l C E ∨ Step l C E t.1 t.2 := by
    by_cases h : ∃ z p,Step l C E z p
    · obtain ⟨z,p,f⟩ := h
      exact ⟨(z,p),Or.inr f⟩
    exact ⟨(0,0),.inl h⟩
  exact Classical.axiomOfChoice e

lemma run (I : Type) [LinearOrder I] [WellFoundedLT I] (l : Tendsto M u atTop)
    (C : ℝ) (S : Set (U u)) :
    ∃ (f : I → U u) (p : I → ℝ),∀ i,End l C (desk S f i) ∨ Step l C (desk S f i) (f i) (p i) := by
  obtain ⟨g,b⟩ := selector l C
  let next (i : I) (t : (j : I) → j< i → U u × ℝ) :=
    g (adjoin ℚ (S ∪ Set.range (fun j : Set.Iio i => (t j.val j.property).1)))
  let a := wellFounded_lt.fix (C:=fun _ => U u × ℝ) next
  let f := fun i => (a i).1
  have eq (i : I) : a i=g (desk S f i) := by
    have w : Set.range (fun j : Set.Iio i => (a j.val).1) = f '' Set.Iio i := by
      ext x
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨j.val,j.property,rfl⟩
      rintro ⟨j,e,rfl⟩
      exact ⟨⟨j,e⟩,rfl⟩
    have e : a i=next i (fun j _ => a j) := wellFounded_lt.fix_eq next i
    rw [e]
    dsimp only [next,desk]
    rw [w]
  refine ⟨f,fun i => (a i).2,fun i => ?_⟩
  change End l C (desk S f i) ∨ Step l C (desk S f i) (a i).1 (a i).2
  rw [eq]
  exact b _

#print axioms selector
#print axioms run
end
end SigmaOrchid

/-! Consecutive choices have combined value at least the prescribed threshold. -/

namespace SigmaOrchid
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaReef (Credit Full Extra Triples Single Double)
open IntermediateField hiding normal
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaCargo (Pair normal normal_swap one)
open SigmaQuota (Cells)
open SigmaContact (G output)
open SigmaQuota (Uniform Row NewAxis)
open SigmaSequence (Fuel desk stage)

variable {C B : ℝ} {S : Set (U u)}
open SigmaHarbor (next_desk)
open SigmaMyrtle (Starts sum_credit)
open Finset
variable {f : Fin (n+1) → U u} {p : Fin (n+1) → ℝ}

lemma two (t : ε≤1) (g : ∀ i,Step l ε (desk S f i) (f i) (p i)) (i : Fin n) :
    ε ≤ p i.castSucc + p i.succ := by
  by_cases h : ε ≤ p i.castSucc
  · exact h.trans (le_add_of_nonneg_right (g _).pay.2.2.1)
  have k : Full l (desk S f i.succ) := by
    rw [next_desk (show i.castSucc < i.succ from Fin.castSucc_lt_succ) (by
      intro j a b
      change i.val < j.val at a
      change j.val < i.val+1 at b
      omega)]
    exact (g _).pair (lt_of_not_ge h)
  rw [(g _).priority k]
  exact t.trans (le_add_of_nonneg_left (g _).pay.2.2.1)

theorem bound (t : ε≤1) (b : Fuel l S B)
    (g : ∀ i,Step l ε (desk S f i) (f i) (p i)) : n*ε ≤ 2*B := by
  have k := (sum_credit (z:=f) (t:=p) b (fun i => (g i).pay)).2
  have c := k (univ.image (@Fin.castSucc n))
  have s := k (univ.image (@Fin.succ n))
  rw [sum_image (Fin.castSucc_injective _).injOn] at c
  rw [sum_image (Fin.succ_injective _).injOn] at s
  have d := sum_le_sum (s:=univ) (fun i _ => two t g i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at d
  linarith only [d,c,s]

#print axioms two
#print axioms bound
end
end SigmaOrchid

/-! A bounded number of adjunctions reaches a field with no further step. -/

namespace SigmaOrchid
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaReef (Credit Full Extra Triples Single Double)
open IntermediateField hiding normal
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaCargo (Pair normal normal_swap one)
open SigmaQuota (Cells)
open SigmaContact (G output)
open SigmaQuota (Uniform Row NewAxis)
open SigmaSequence (Fuel desk stage)

variable {C B : ℝ} {S : Set (U u)}
open SigmaHarbor (next_desk)
open SigmaMyrtle (Starts sum_credit)
open Finset

lemma stop (g : Fuel l S B) (e : ε ≤ 1) (t : 2*B < n*ε) :
    ∃ T : Finset (U u),T.card ≤ n ∧ (∀ x∈T,x∈small (rate_top l)) ∧
      End l ε (adjoin ℚ (S ∪ (T : Set (U u)))) := by
  obtain ⟨f,p,h⟩ := run (Fin (n+1)) l ε S
  have a : {i | End l ε (desk S f i)}.Nonempty := by
    by_contra k
    exact t.not_ge (bound e g (fun i => (h i).resolve_left (fun w => k ⟨i,w⟩)))
  obtain ⟨i,r,j⟩ := wellFounded_lt.has_min _ a
  refine ⟨(Iio i).image f,?_,?_,?_⟩
  · apply card_image_le.trans
    rw [Fin.card_Iio]
    exact Nat.le_of_lt_succ i.isLt
  · intro x hx
    obtain ⟨v,u,rfl⟩ := mem_image.mp hx
    exact ((h v).resolve_left (fun b => j v b (mem_Iio.mp u))).pay.1
  · rw [coe_image,coe_Iio]
    exact r

#print axioms stop
end
end SigmaOrchid

/-! A terminal field contains every supported split and the following state. -/

namespace SigmaOrchid
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaReef (Credit Full Extra Triples Single Double)
open IntermediateField hiding normal
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaCargo (Pair normal normal_swap one)
open SigmaQuota (Cells)
open SigmaContact (G output)
open SigmaWake (Transition)
open SigmaTri (cl)
open SigmaSequence (Fuel desk stage)

variable {C B : ℝ} {S : Set (U u)}
open SigmaHarbor (next_desk)
open SigmaMyrtle (Starts sum_credit)
open Finset
variable {X : ℕ → ℕ}

structure Closed (l : Tendsto M u atTop) (X : ℕ → ℕ) (E : IntermediateField ℚ (U u)) : Prop where
  acl : E.acl=E
  single : ∀ {w x a c y b},Single u w M x a c y b →
    N u a*N u x^2∈E → N u c∈E → N u x∈E
  double : ∀ {w x a c y b},Double u w M x a c y b →
    N u x*N u a∈E → N u c∈E → N u x∈E
  powers : ∀ {w k P q a y b},Transition u M w k P q a y b →
    N u a*N u q^k∈E → N u a∈E ∧ N u q∈E ∧ N u b*N u y^2∈E
  triple : ∀ {w a q r y b},Starts u X M a q r → Cells u M a q r y b →
    Triples u w M q a r y b → normal u q a r∈E →
    N u a∈E ∧ N u q∈E ∧ N u r∈E ∧ N u b*N u y^2∈E

def Revenue (l : Tendsto M u atTop) (X : ℕ → ℕ) (ε : ℝ) :=
  ∀ (a q r y b : ℕ → ℕ) (E : IntermediateField ℚ (U u)),
    Starts u X M a q r → Cells u M a q r y b → SigmaFerry.Fresh E a q r →
    Credit l E (N u q) ε

lemma End.closed (h : End l ε E) (e : ε≤1) (j : Revenue l X ε) : Closed l X E.acl := by
  refine ⟨acl_acl _,?_,?_,?_,?_⟩
  · intro w x a c y b g m v
    by_contra z
    exact h.full e (SigmaReef.single l g m v z)
  · intro w x a c y b g m v
    by_contra z
    exact h.full e (SigmaReef.double l g m v z)
  · intro w n P q a y b g x
    have r : N u q∈E.acl := by
      by_contra v
      exact h.full e (g.full l x v)
    have m := E.acl.div_mem x (pow_mem r n)
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ g.qnz)] at m
    exact ⟨m,r,g.out m r⟩
  intro w a q r y b s g m v
  obtain ⟨p,d,t⟩ := (SigmaReef.dichotomy l m v (h.full e) (h.extra e)).resolve_right
    (fun f => h.quiet e (j _ _ _ _ _ E s g f))
  refine ⟨p,d,t,?_⟩
  rw [←(g.check l).eq,output,G,G]
  repeat' first | assumption | apply add_mem | apply sub_mem | apply pow_mem | apply mul_mem | apply one_mem

#print axioms Closed
#print axioms Revenue
#print axioms End.closed
end
end SigmaOrchid

/-! A bounded fuel supply permits only finitely many additions, uniformly in the initial field. -/

namespace SigmaOrchid
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaReef (Credit Full Extra Triples Single Double)
open IntermediateField hiding normal
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaCargo (Pair normal normal_swap one)
open SigmaQuota (Cells)
open SigmaContact (G output)
open SigmaWake (Transition)
open SigmaTri (cl)
open SigmaSequence (Fuel desk stage)

variable {C B : ℝ} {S : Set (U u)}
open SigmaHarbor (next_desk)
open SigmaMyrtle (Starts sum_credit)
open Finset
variable {X : ℕ → ℕ}

theorem space (l : Tendsto M u atTop) (miss : ∀ i,¬Squarefree (X i)) (B : ℝ) :
    ∃ n : ℕ,∀ S : Set (U u), Fuel l S B → ∃ T : Finset (U u), T.card ≤ n ∧
      (∀ x∈cl (S∪(T:Set (U u))),x∈small (rate_top l)) ∧ Closed l X (cl (S∪(T:Set (U u)))) := by
  obtain ⟨ε,p,b,j⟩ := SigmaJasmine.gain l miss
  obtain ⟨n,h⟩ := exists_nat_gt (2*B/ε)
  refine ⟨n,?_⟩
  intro S g
  obtain ⟨T,card,u,e⟩ := stop g b.le ((div_lt_iff₀ p).mp h)
  refine ⟨T,card,?_,e.closed b.le j⟩
  intro x hx
  refine SigmaHarbor.bounded (l:=l) ?_ hx
  rintro a (k|k)
  · exact g.1 _ k
  exact u _ k

#print axioms space
end
end SigmaOrchid

/-! Propagate across one row, requiring sampling only in the case of distinct square factors. -/

namespace SigmaOrchid
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaReef (Credit Full Extra Triples Single Double)
open IntermediateField hiding normal
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaCargo (Pair normal normal_swap one)
open SigmaQuota (Cells)
open SigmaContact (G output)
open SigmaWake (Transition)
open SigmaTri (cl)
open SigmaSequence (Fuel desk stage)

variable {C B : ℝ} {S : Set (U u)}
open SigmaHarbor (next_desk)
open SigmaMyrtle (Starts sum_credit)
open Finset
variable {X : ℕ → ℕ}
open SigmaHarbor (Mixed)
open SigmaSail (Row Power power All)
variable {t : ℕ → ℕ}

lemma Closed.first (h : Closed l X E) (g : Single u w M x a c y b)
    (t : N u a*N u x^2∈E) (m : N u c∈E) :
    N u x∈E ∧ N u a∈E ∧ N u b*N u y^2∈E := by
  have z := h.single g t m
  have d : N u x≠0 := prime_nz (g.mono fun _ e => e.px)
  have e := E.div_mem t (pow_mem z 2)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ d)] at e
  refine ⟨z,e,?_⟩
  rw [SigmaCargo.advance (L:=id) (V:=M) g,SigmaCargo.out]
  exact sub_mem (mul_mem (mul_mem m (add_mem e (one_mem _)))
    (add_mem (add_mem (pow_mem z _) z) (one_mem _))) (one_mem _)

lemma Closed.mixed (h : Closed l X E)
    (g : ∀ᶠ i in u,Mixed w (M i) (x i) (a i) (q i) (r i) (y i) (b i))
    (f : Cells u M a q r y b → Starts u X M a q r)
    (t : N u x∈E) :
    N u a∈E ∧ N u q∈E ∧ N u r∈E ∧ N u b*N u y^2∈E := by
  have e : normal u q a r∈E := by
    have k := N_eq (g.mono fun _ p => p.1)
    rw [k] at t
    simpa only [normal,sq,N_mul] using t
  by_cases z : ∀ᶠ i in u,r i=1 ∧ SigmaCargo.Cell w (M i) (q i) (a i) 1 (y i) (b i)
  · have m : N u r=1 := (N_eq (S:=fun _ => 1) (z.mono fun _ k => k.1)).trans (one _)
    rw [normal,m,mul_one] at e
    obtain ⟨g,v,p⟩ := h.first (c:=fun _ => 1) (y:=y) (b:=b) (w:=w)
      (z.mono fun _ k => k.2) e (by rw [one];exact one_mem _)
    exact ⟨v,g,by rw [m];exact one_mem _,p⟩
  have j := (g.and (Ultrafilter.eventually_not.mpr z)).mono fun _ b => b.1.2.resolve_left b.2
  exact h.triple (w:=w) (f (j.mono fun _ p => p.1)) (j.mono fun _ p => p.1) (j.mono fun _ p => p.2) e

lemma process (h : Closed l X E)
    (g : ∀ᶠ i in u,Row (M i) (x i) (t i) (a i) (q i) (r i) (y i) (b i))
    (f : Cells u M a q r y b → Starts u X M a q r)
    (s : N u x∈E) :
    N u a∈E ∧ N u q∈E ∧ N u r∈E ∧ N u t∈E := by
  rw [N_eq (g.mono fun _ e => e.output),SigmaRank.eval_state]
  by_cases v : ∀ᶠ i in u,Power (M i) (x i) (a i) (q i) (r i) (y i) (b i)
  · rw [N_eq (v.mono fun _ e => e.eq),N_mul,SigmaWake.N_pow] at s
    obtain ⟨a₀,q₀,w⟩ := h.powers (power v) s
    exact ⟨a₀,q₀,by rw [N_eq (v.mono fun _ e => e.double)];exact q₀,w⟩
  exact h.mixed ((g.and (Ultrafilter.eventually_not.mpr v)).mono
    fun _ e => e.1.path.resolve_right e.2) f s


def Marked (u : Ultrafilter ℕ) (X M x t : ℕ → ℕ) :=
  ∃ a q r y b : ℕ → ℕ,(∀ᶠ i in u,Row (M i) (x i) (t i) (a i) (q i) (r i) (y i) (b i)) ∧
    (Cells u M a q r y b → Starts u X M a q r)

lemma forward (h : Closed l X E) (v : Marked u X M x t) (s : N u x∈E) :
    All u E x ∧ N u t∈E := by
  obtain ⟨a,q,r,y,b,g,f⟩ := v
  obtain ⟨u',v',w,m⟩ := process h g f s
  exact ⟨Row.all g u' v' w,m⟩

#print axioms Closed.first
#print axioms Closed.mixed
#print axioms process
#print axioms Marked
#print axioms forward
end
end SigmaOrchid

/-! A uniform bound on the number of generators for all shifts and their varying divisors. -/

namespace SigmaOrchid
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaReef (Credit Full Extra Triples Single Double)
open IntermediateField hiding normal
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaCargo (Pair normal normal_swap one)
open SigmaQuota (Cells)
open SigmaContact (G output)
open SigmaWake (Transition)
open SigmaTri (cl)
open SigmaSequence (Fuel desk stage)

variable {C B : ℝ} {S : Set (U u)}
open SigmaHarbor (next_desk)
open SigmaMyrtle (Starts sum_credit)
open Finset
variable {X : ℕ → ℕ}
open SigmaHarbor (Mixed)
open SigmaSail (Row Power power All)
variable {t : ℕ → ℕ}

theorem track (l : Tendsto M u atTop) (miss : ∀ i,¬Squarefree (X i)) (k : ℕ) :
    ∃ n : ℕ,∀ V : ℕ → ℕ → ℕ, (∀ᶠ i in u,0< V 0 i ∧ V 0 i≤ M i^k) →
      (∀ j,Marked u X M (V j) (V (j+1))) →
      ∃ T : Finset (U u), T.card ≤ n ∧
        (∀ x∈cl ((Base l : Set (U u))∪(T:Set (U u))),x∈small (rate_top l)) ∧
        ∀ j, All u (cl ((Base l : Set (U u))∪(T:Set (U u)))) (V j) := by
  obtain ⟨n,h⟩ := space l miss k
  refine ⟨n+1,?_⟩
  intro V v g
  obtain ⟨T,t,w,c⟩ := h _ (SigmaSequence.seed l v)
  refine ⟨insert (N u (V 0)) T,(card_insert_le _ _).trans (Nat.add_le_add_right t 1),?_⟩
  rw [coe_insert,Set.union_insert,←Set.insert_union]
  refine ⟨w,?_⟩
  have a : ∀ j,N u (V j)∈cl (insert (N u (V 0)) (Base l : Set (U u))∪(T:Set (U u))) := by
    intro j
    induction j with
    | zero => exact le_acl _ (subset_adjoin ℚ _ (.inl (Set.mem_insert _ _)))
    | succ j ih => exact (forward c (g j) ih).2
  exact fun j => (forward c (g j) (a j)).1

#print axioms track
end
end SigmaOrchid
