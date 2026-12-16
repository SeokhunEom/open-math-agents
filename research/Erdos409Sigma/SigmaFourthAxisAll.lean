import SigmaTripleChartsAll

/-! A transition with its input state held fixed pays for the next prime as well as the chosen logarithmic coordinate. -/

namespace SigmaFourthAxis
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
open ArithmeticJacobian hiding logdet
open SigmaGenericPair (variableAt)
open SigmaThreeMin (phi Step disjoint)
open SigmaRank (Cell Chart point factor diff_point)
open SigmaRelativeBudget hiding factor
open SigmaTripleCharts

variable {I : Type} [Fintype I] {u : Ultrafilter ℕ} {m q a r b : ℕ → ℕ} {C : ℕ}
variable {l : Tendsto m u atTop} {x : I → U u} {d : I → Derivation ℚ (U u) (U u)}
variable {g : U u} {δ : Derivation ℚ (U u) (U u)}

lemma price {m q a r b : ℕ} (h : Cell m q a r b) :
    Pays 0 (fun j (_ : Unit) => point (q:ℚ) a j) (fun j => (r:ℚ)*factor (q:ℚ) a j) := by
  intro v
  cases v with
  | fin v =>
    obtain ⟨j,hj⟩ := h.price v
    refine ⟨j,?_⟩
    have k := v.abv.pos (show (r:ℚ)≠0 by exact_mod_cast h.yp.ne')
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h;cases h)),
      neg_zero,sub_nonneg,Place.abv_fin,map_mul,
      Real.log_mul k.ne' (v.abv.pos (h.factor_ne j)).ne']
    rw [SigmaRank.Pays,ord,Int.cast_natCast] at hj
    change fee (point (q:ℚ) a j) v.place≤_
    linarith only [hj]
  | inf v =>
    refine ⟨.base,?_⟩
    have hg := infinite (x:=(r:ℚ)) (D:=1) one_pos (by
      rw [one_mul,Rat.cast_natCast]
      exact_mod_cast h.yp) v (fun _ : Unit => point (q:ℚ) a .base)
    simpa only [Real.log_one,factor,mul_one] using hg

lemma of_step {m q a r b : ℕ} (l : 256≤ m) (e : Step m q a r b) (n : q≠a) :
    Cell m q a r b := by
  refine ⟨l,e.src.qp,e.src.ap,e.dst.qp,e.dst.ap.pos,n,e.src.lq,e.dst.lq,e.src.cap,?_⟩
  apply Nat.add_right_cancel (m:=1)
  rw [e.eq]
  unfold phi SigmaRank.nextVal
  ring

#print axioms price
#print axioms of_step
end
end SigmaFourthAxis

/-! The product of two positive integers at least as large as the scale cannot have grade one. -/

namespace SigmaFourthAxis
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
open ArithmeticJacobian hiding logdet
open SigmaGenericPair (variableAt)
open SigmaThreeMin (phi Step disjoint)
open SigmaRank (Cell Chart point factor diff_point)
open SigmaRelativeBudget hiding factor
open SigmaTripleCharts

variable {I : Type} [Fintype I] {u : Ultrafilter ℕ} {m q a r b : ℕ → ℕ} {C : ℕ}
variable {l : Tendsto m u atTop} {x : I → U u} {d : I → Derivation ℚ (U u) (U u)}
variable {g : U u} {δ : Derivation ℚ (U u) (U u)}

lemma large_product (l : Tendsto m u atTop)
    (g : ∀ᶠ i in u,m i≤ q i ∧ m i≤ r i) :
    ¬ Grade l (variableAt u q*variableAt u r) 1 := by
  intro h
  let v := fun i => q i*r i
  have e : variableAt u v=variableAt u q*variableAt u r := by
    change liftQ u (castSeq v)=_
    rw [show castSeq v=castSeq q*castSeq r by funext i;simp [castSeq,v],map_mul]
    rfl
  rw [←e] at h
  have j := (fits_mk (v:=castSeq v)).mp (grade_one.mp h).2 (1/2) (by norm_num)
  obtain ⟨i,hi,t,p,k⟩ := (g.and (j.and ((l.eventually (eventually_gt_atTop 0)).and
    ((rate_top l).eventually (eventually_gt_atTop 0))))).exists
  have b : m i^2≤ v i := by rw [sq];exact Nat.mul_le_mul hi.1 hi.2
  have z : 0< v i := (pow_pos p 2).trans_le b
  change height (v i:ℚ)-rate m i≤1/2*rate m i at t
  rw [log_nat z.ne'] at t
  have a := Real.log_le_log (show 0<(m i:ℝ)^2 by positivity) (by exact_mod_cast b : (m i:ℝ)^2≤ v i)
  rw [Real.log_pow,Nat.cast_ofNat] at a
  change 2*rate m i≤_ at a
  linarith only [t,a,k]

lemma contains {E : Type} [Field E] [CharZero E] {A : IntermediateField ℚ E}
    {x a : E} (hx : x∈A) (ha : a∈A) (j : Chart) : point x a j∈A := by
  cases j with
  | base => exact hx
  | other => exact ha
  | next =>
    unfold point SigmaRank.nextVal
    exact add_mem (add_mem (mul_mem ha (add_mem (add_mem (pow_mem hx _) hx) (one_mem _)))
      (pow_mem hx _)) hx
  | critical i j =>
    have t : a*x^2∈A := mul_mem ha (pow_mem hx _)
    unfold point SigmaRank.cubic SigmaRank.disc
    apply div_mem <;> apply pow_mem
    · exact add_mem (add_mem (add_mem (mul_mem (ofNat_mem _ _) (pow_mem hx _))
        (mul_mem (ofNat_mem _ _) (pow_mem hx _))) (mul_mem (ofNat_mem _ _) hx)) (ofNat_mem _ _)
    exact sub_mem (add_mem (sub_mem (mul_mem (ofNat_mem _ _) (pow_mem t _))
      (mul_mem (ofNat_mem _ _) (pow_mem t _))) (mul_mem (ofNat_mem _ _) t)) (ofNat_mem _ _)

#print axioms large_product
#print axioms contains
end
end SigmaFourthAxis

/-! Transport the rank charts to one new variable with derivative one, using the multiplier qr. -/

namespace SigmaFourthAxis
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
open ArithmeticJacobian hiding logdet
open SigmaGenericPair (variableAt)
open SigmaThreeMin (phi Step disjoint)
open SigmaRank (Cell Chart point factor diff_point)
open SigmaRelativeBudget hiding factor
open SigmaTripleCharts

variable {I : Type} [Fintype I] {u : Ultrafilter ℕ} {m q a r b : ℕ → ℕ} {C : ℕ}
variable {l : Tendsto m u atTop} {x : I → U u} {d : I → Derivation ℚ (U u) (U u)}
variable {g : U u} {δ : Derivation ℚ (U u) (U u)}

abbrev coords (u : Ultrafilter ℕ) (q a : ℕ → ℕ) := point (variableAt u q) (variableAt u a)

lemma pt (u : Ultrafilter ℕ) (q a : ℕ → ℕ) (j : Chart) :
    liftQ u (fun i => point (q i:ℚ) (a i) j)=coords u q a j :=
  (SigmaRank.transport_point (φ:=RingHom.id (U u)) (x:=variableAt u q)
    (a:=variableAt u a) (s:=castSeq q) (t:=castSeq a) rfl rfl j).symm

lemma fac (u : Ultrafilter ℕ) (q a : ℕ → ℕ) (j : Chart) :
    liftQ u (fun i => factor (q i:ℚ) (a i) j)=factor (variableAt u q) (variableAt u a) j :=
  (SigmaRank.transport_factor (φ:=RingHom.id (U u)) (x:=variableAt u q)
    (a:=variableAt u a) (s:=castSeq q) (t:=castSeq a) rfl rfl j).symm

lemma charts (h : ∀ᶠ i in u,Cell (m i) (q i) (a i) (r i) (b i))
    (one : δ (variableAt u q)=1) (zero : δ (variableAt u a*variableAt u q^2)=0) :
    (∀ j,δ (coords u q a j)≠0) ∧
    Paid 0 (variableAt u q*variableAt u r) (fun j (_ : Unit) => coords u q a j)
      (fun j => δ (coords u q a j)/coords u q a j) := by
  have p (j) : coords u q a j≠0 := by
    rw [←pt]
    exact mk_ne_zero.mpr (h.mono fun _ i => i.point_ne j)
  have nq : variableAt u q≠0 := p .base
  have e j := diff_point δ (x:=variableAt u q) p zero j
  simp only [SigmaRank.ld,one] at e
  constructor
  · intro j bad
    have n : factor (variableAt u q) (variableAt u a) j≠0 := by
      rw [←fac]
      exact mk_ne_zero.mpr (h.mono fun _ i => i.factor_ne j)
    have f := e j
    unfold coords at bad
    rw [bad,zero_div] at f
    exact mul_ne_zero n (one_div_ne_zero nq) f.symm
  apply paid (f:=fun i j (_ : Unit) => point (q i:ℚ) (a i) j)
    (y:=fun i j => (r i:ℚ)*factor (q i:ℚ) (a i) j) (fun j _ => pt u q a j) _ (h.mono fun _ v => price v)
  intro j
  change liftQ u (castSeq r*(fun i => factor (q i:ℚ) (a i) j))=_
  rw [map_mul,fac,coords,e j]
  change variableAt u r*_=_
  field_simp

#print axioms pt
#print axioms fac
#print axioms charts
end
end SigmaFourthAxis

/-! The prime decomposition of a known state is algebraic as soon as that state has a further prime transition. -/

namespace SigmaFourthAxis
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
open ArithmeticJacobian hiding logdet
open SigmaGenericPair (variableAt)
open SigmaThreeMin (phi Step disjoint)
open SigmaRank (Cell Chart point factor diff_point)
open SigmaRelativeBudget hiding factor
open SigmaTripleCharts

variable {I : Type} [Fintype I] {u : Ultrafilter ℕ} {m q a r b : ℕ → ℕ} {C : ℕ}
variable {l : Tendsto m u atTop} {x : I → U u} {d : I → Derivation ℚ (U u) (U u)}
variable {g : U u} {δ : Derivation ℚ (U u) (U u)}

theorem rigid (h : Covered l x d g)
    (p : ∀ᶠ i in u,Cell (m i) (q i) (a i) (r i) (b i))
    (hq : Grade l (variableAt u q) 1) (s : variableAt u a*variableAt u q^2∈Hull x) :
    variableAt u q∈Hull x ∧ variableAt u a∈Hull x := by
  have nq : variableAt u q≠0 := (large (x:=q) l (p.mono fun _ v => v.low.le)).1
  have nr : variableAt u r≠0 := (large (x:=r) l (p.mono fun _ v => v.high.le)).1
  have recover {A : IntermediateField ℚ (U u)} (q' : variableAt u q∈A)
      (t : variableAt u a*variableAt u q^2∈A) : variableAt u a∈A := by
    have v := div_mem t (pow_mem q' 2)
    rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ nq)] at v
  suffices i : variableAt u q∈Hull x from ⟨i,recover i s⟩
  by_contra n
  obtain ⟨w,k⟩ := coordinates (grows h.1.ai n)
  have t := fiber k
  have e : Relative l (Hull (extend x (variableAt u q))) (w (.inr ())) :=
    relative h (grade_small hq) n t
  have v : variableAt u q∈Hull (extend x (variableAt u q)) := axis (extend x (variableAt u q)) (.inr ())
  have b := recover v (inc s)
  obtain ⟨nz,pay⟩ := charts p t.own (t.zero s)
  have j := no_gain e v hq t.own (mul_ne_zero nq nr) (Loss.zero (rate_top l)) (contains v b) nz pay
  exact large_product l (q:=q) (r:=r) (p.mono fun _ i => ⟨i.low.le,i.high.le⟩) j

theorem propagate {B : ℕ → ℕ} (h : Covered l x d g) (cp : SigmaEnvelope.Slow B)
    (p : ∀ᶠ i in u,Step (m i) (q i) (a i) (r i) (b i) ∧ q i≠a i ∧ q i≤ B (m i)*m i)
    (s : variableAt u a*variableAt u q^2∈Hull x) :
    variableAt u q∈Hull x ∧ variableAt u a∈Hull x := by
  apply rigid h (m:=m) (r:=r) (b:=b) _ (mobile l cp (p.mono fun _ v => ⟨v.1.src.lq,v.2.2⟩)) s
  filter_upwards [p,l.eventually (eventually_ge_atTop 256)] with i hi n
  exact of_step n hi.1 hi.2.1

#print axioms rigid
#print axioms propagate
end
end SigmaFourthAxis
