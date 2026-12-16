import SigmaSaturationAll

/-! The derivative in the square-base direction is a unit at the next square base. -/

namespace SigmaTwoPartials
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaSharedBound
open SigmaSharedFrame SigmaLookup SigmaGenericPair SigmaDenominators SigmaBracketBound SigmaDense
open SigmaThreeMin (Step phi disc)
open Real (log)

variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop} {C : ℕ}
variable {P Q : Partial l} {x y : U u}

def slope (q a : ℕ) := (a+1)*(2*q+1)

lemma unit_slope {N q a r b : ℕ} (h : Step N q a r b)
    (n : 3*C< N) (g : a≤ C*N) : r.Coprime (slope q a) := by
  have d : disc a< r^2 := by
    have z := Nat.mul_lt_mul_of_pos_right n h.src.scale
    have w := Nat.mul_le_mul_left 3 g
    have p := Nat.pow_le_pow_left h.dst.lq.le 2
    rw [sq] at p
    unfold disc
    rw [mul_assoc] at z
    omega
  exact (h.square_unit.mul_right (h.linear_unit d)).of_dvd_left
    (dvd_pow_self r (by decide))

lemma phi_lift (u : Ultrafilter ℕ) (q : ℕ → ℕ) :
    variableAt u (phi ∘ q)=variableAt u q^2+variableAt u q+1 := by
  let w := fun i => (q i:ℚ)
  have f : (fun i => ((phi ∘ q) i:ℚ))=w^2+w+1 := by
    funext i
    simp only [Function.comp_apply,phi,Pi.add_apply,Pi.pow_apply,Pi.one_apply,w,
      Nat.cast_add,Nat.cast_pow,Nat.cast_one]
  rw [variableAt,f,map_add,map_add,map_pow,map_one]
  rfl

lemma slope_lift (u : Ultrafilter ℕ) (q a : ℕ → ℕ) :
    variableAt u (fun i => slope (q i) (a i)) =
      (variableAt u a+1)*(2*variableAt u q+1) := by
  let w := fun i => (q i:ℚ)
  let z := fun i => (a i:ℚ)
  have f : (fun i => (slope (q i) (a i):ℚ))=(z+1)*(2*w+1) := by
    funext i
    simp [w,z,slope]
  rw [variableAt,f,map_mul,map_add,map_add,map_mul,map_one,map_ofNat]
  rfl

#print axioms unit_slope
#print axioms phi_lift
#print axioms slope_lift
end
end SigmaTwoPartials

/-! The two directions differentiate the same square transition over the rational field. -/

namespace SigmaTwoPartials
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaSharedBound
open SigmaSharedFrame SigmaLookup SigmaGenericPair SigmaDenominators SigmaBracketBound SigmaDense
open SigmaThreeMin (Step phi disc)
open Real (log)

variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop} {C : ℕ}
variable {P Q : Partial l} {x y : U u}

abbrev dv (P : Partial l) := SigmaJacobianPlane.raiseBase ℚ P (fun q =>
  P.map_algebraMap ⟨_,(baseField l).algebraMap_mem q⟩)

lemma swap (x y : U u) : Plane x y=Plane y x := by
  rw [Plane,Plane,Set.pair_comm]

lemma range (u : Ultrafilter ℕ) (q a : ℕ → ℕ) :
    Set.range (pair u q a)={variableAt u q,variableAt u a} := by
  ext x
  constructor
  · rintro ⟨(_|_),rfl⟩
    · exact Or.inr rfl
    exact Or.inl rfl
  rintro (h|h)
  · exact ⟨true,h.symm⟩
  exact ⟨false,(Set.mem_singleton_iff.mp h).symm⟩

lemma state {w v s t : U u} (e : t*s^2+1=(v+1)*(w^2+w+1)) :
    IsAlgebraic (Plane w v) (t*s^2) := by
  apply mem_acl.mp
  apply le_acl
  have i : w∈Plane w v := subset_adjoin ℚ _ (Or.inl rfl)
  have j : v∈Plane w v := subset_adjoin ℚ _ (Or.inr rfl)
  rw [show t*s^2=(v+1)*(w^2+w+1)-1 from eq_sub_of_add_eq e]
  exact sub_mem (mul_mem (add_mem j (one_mem _)) (add_mem (add_mem (pow_mem i _) i)
    (one_mem _))) (one_mem _)

lemma slopes {P Q : Partial l}
    (e : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i))
    (h : SigmaBracketBound.axes P Q (pair u q a)) :
    dv P (variableAt u b*variableAt u r^2) = variableAt u (fun i => slope (q i) (a i)) ∧
    dv Q (variableAt u b*variableAt u r^2) = variableAt u (phi ∘ q) := by
  have d := eq_sub_of_add_eq (step e)
  change P (variableAt u q)=1 ∧ P (variableAt u a)=0 ∧
    Q (variableAt u q)=0 ∧ Q (variableAt u a)=1 at h
  have m (D : Partial l) (v : U u) : dv D v=D v := rfl
  rw [d,slope_lift,phi_lift,m,m]
  simp only [map_sub,map_add,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.map_one_eq_zero,smul_eq_mul,nsmul_eq_mul,h.1,h.2.1,h.2.2.1,h.2.2.2]
  constructor <;> norm_num

#print axioms swap
#print axioms range
#print axioms state
#print axioms slopes
end
end SigmaTwoPartials

/-! Bounds on the coordinates may grow with the level, more slowly than its logarithm. -/

namespace SigmaEnvelope
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta SigmaLookup SigmaGenericPair SigmaDenominators SigmaBracketBound
open Real (log)

structure Slow (B : ℕ → ℕ) : Prop where
  pos : ∀ n, 0 < B n
  below : ∀ k : ℝ, ∀ᶠ n : ℕ in atTop, k * B n < log n

variable {u : Ultrafilter ℕ} {N x B : ℕ → ℕ}

structure Cap (B : ℕ → ℕ) : Prop where
  pos : ∀ n, 0 < B n
  moderate : ∀ k : ℝ, 0 < k → ∀ᶠ n : ℕ in atTop, k * log (B n) < log n

lemma Slow.cap (p : Slow B) : Cap B := by
  refine ⟨p.pos,fun k hk => ?_⟩
  filter_upwards [p.below k] with n h
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg _)) hk.le) h

theorem constant {C : ℕ} (p : 0<C) : Cap (fun _ => C) :=
  Slow.cap ⟨fun _ => p, fun k => (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop (k*(C:ℝ)))⟩

lemma Cap.unit (p : Cap B) (n : ℕ) : 1 ≤ (B n:ℝ) := by exact_mod_cast p.pos n

lemma Cap.cheap (p : Cap B) (l : Tendsto N u atTop) :
    Tiny u (rate N) (fun i => log (B (N i))) := by
  intro ε he
  filter_upwards [l.eventually (p.moderate (1/ε) (by positivity))] with i h
  rw [div_mul_eq_mul_div,one_mul] at h
  exact ((div_lt_iff₀' he).mp h).le

lemma Cap.cube (p : Cap B) : ∀ᶠ n : ℕ in atTop, (B n)^3 ≤ n := by
  filter_upwards [p.moderate 3 (by norm_num),eventually_gt_atTop 0] with n h g
  have v : 0 < (B n:ℝ) := by exact_mod_cast p.pos n
  suffices (B n:ℝ)^3 ≤ n by exact_mod_cast this
  rw [←Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow]
  exact_mod_cast h.le

lemma Cap.triple (p : Cap B) : ∀ᶠ n : ℕ in atTop, 3*B n < n := by
  filter_upwards [p.cube,eventually_gt_atTop 3] with n h g
  by_cases w : B n≤1
  · omega
  have d : 3 < (B n)^2 := by nlinarith
  rw [pow_succ] at h
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right d (p.pos n)) h

lemma Cap.light (l : Tendsto N u atTop) (p : Cap B)
    (h : ∀ᶠ i in u,N i< x i ∧ x i≤ B (N i)*N i) :
    Light l (variableAt u x) := by
  refine ⟨nat_mem l x,fits_mk.mpr ((p.cheap l).mono ?_)⟩
  filter_upwards [h,l.eventually (eventually_gt_atTop 0)] with i hi ni
  have pp := p.pos (N i)
  have xi := ni.trans hi.1
  rw [log_nat (ni.trans hi.1).ne',rate,sub_le_iff_le_add,←Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hi.2)

#print axioms Slow.cap
#print axioms constant
#print axioms Cap.cheap
#print axioms Cap.cube
#print axioms Cap.triple
#print axioms Cap.light
end
end SigmaEnvelope

/-! Saturation applies to the first transition of a rich two-step window, in both directions. -/

namespace SigmaTwoPartials
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaSharedBound
open SigmaSharedFrame SigmaLookup SigmaGenericPair SigmaDenominators SigmaBracketBound SigmaDense
open SigmaThreeMin (Step phi disc)
open Real (log)

variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop} {C : ℕ → ℕ}
variable {P Q : Partial l} {x y : U u}

theorem normalize (cp : SigmaEnvelope.Cap C) (d : Sample u N q a)
    (e : ∀ᶠ i in u, Window (C (N i)) (N i) (q i) (a i) (r i) (b i))
    (h : SigmaBracketBound.axes P Q (pair u q a))
    (m : x∈fieldAt (Set.range (pair u q a))) (f : Light l x) :
    Light l (variableAt u r*P x) ∧ Light l (variableAt u r*Q x) := by
  have g := e.mono fun _ i => i.edge
  have t := state (step g)
  have v := slopes g h
  have n : ∀ m, 1≤ (C m:ℝ) := cp.unit
  have hq := SigmaEnvelope.Cap.light l cp (x:=q) (e.mono fun _ i => ⟨i.edge.src.lq,i.upper.1⟩)
  have ha := SigmaEnvelope.Cap.light l cp (x:=a) (e.mono fun _ i => ⟨i.edge.src.la,i.upper.2.1⟩)
  rw [fieldAt,range] at m
  have p : IsAlgebraic (Plane (variableAt u q) (variableAt u a)) x := mem_acl.mp m
  constructor
  · rw [swap] at p t
    refine SigmaSaturation.derivative l d.second (g.mono fun _ i => ⟨i.src.la.le,i.src.lq.le⟩)
      ha.2 hq.2 (D₀:=dv P) h.2.1 h.1 t v.1 n (cp.cheap l) ?_ p f
    filter_upwards [e,l.eventually cp.triple] with i w j
    refine ⟨w.edge.dst.ap.pos,w.edge.dst.qp.pos,by unfold slope;positivity,
      unit_slope w.edge j w.upper.2.1,?_⟩
    exact_mod_cast w.upper.1.trans (Nat.mul_le_mul_left _ w.edge.dst.lq.le)
  refine SigmaSaturation.derivative l d.first (g.mono fun _ i => ⟨i.src.lq.le,i.src.la.le⟩)
    hq.2 ha.2 (D₀:=dv Q) h.2.2.1 h.2.2.2 t v.2 n (cp.cheap l) ?_ p f
  filter_upwards [e] with i w
  refine ⟨w.edge.dst.ap.pos,w.edge.dst.qp.pos,Nat.succ_pos _,w.edge.unit_b.2.symm,?_⟩
  exact_mod_cast w.upper.2.1.trans (Nat.mul_le_mul_left _ w.edge.dst.lq.le)

#print axioms normalize
end
end SigmaTwoPartials
