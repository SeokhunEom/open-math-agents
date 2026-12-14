import SigmaParallelGapsAll

/-! At each finite place, choose the affine form whose prescribed divisor is nonunit. The other divisor is a unit there. -/

namespace SigmaSplitModuli
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear
open SigmaParallelGaps
open SigmaFork (Equation substitute pull_back)

variable {k u v x y a b d m r : ℕ} {P : FinPlace ℚ}

lemma compare_dvd (h : u∣x) (hx : 0< x) (P : FinPlace ℚ) :
    ord P (u:ℤ)≤ ord P (x:ℤ) := by
  obtain ⟨w,rfl⟩ := h
  have p := Nat.pos_of_mul_pos_left hx
  have q := Nat.pos_of_mul_pos_right hx
  rw [Nat.cast_mul,ord.mul _ (by omega : (u:ℤ)≠0) (by omega : (w:ℤ)≠0)]
  exact le_add_of_nonneg_right (ord.nonneg _ _)

lemma log_gain (div : u∣x) (n : 0< x) (l : 0< y) (c : u.Coprime y)
    (e : 0< ord P (u:ℤ)) : ord P (u:ℤ)≤ log (P.abv ((y:ℚ)/x)) := by
  have p := (P.abv.pos (show (x:ℚ)≠0 by exact_mod_cast n.ne')).ne'
  rw [map_div₀,unit_nat e l c,Real.log_div one_ne_zero p,Real.log_one,zero_sub,
    ←Int.cast_natCast (R:=ℚ) x]
  exact compare_dvd div n _

lemma other (g : u.Coprime v) (h : 0< v) (e : 0< ord P (u:ℤ)) : ord P (v:ℤ)=0 := by
  rw [ord,Int.cast_natCast,unit_nat e h g,Real.log_one,neg_zero]

lemma away (e : 0< ord P (u:ℤ)) (h : u∣d) : P.abv (d:ℚ)≠1 := by
  intro t
  rw [ord,Int.cast_natCast,unit_dvd P h t,Real.log_one,neg_zero] at e
  exact lt_irrefl _ e

def up {T : Type} [CommSemiring T] (r b : T) := b*r^2+1
def lo {T : Type} [CommSemiring T] (r b : T) := b*(r^2+r+1)

def form {T : Type} [CommSemiring T] (r b : T) (j : Option Bool) :=
  j.elim b (fun t => if t then nextVal r b else up r b)

def gain {T : Type} [Field T] (r b : T) (j : Option Bool) :=
  j.elim 1 (fun t => if t then lo r b/nextVal r b else b*r^2/up r b)

structure Rule (d r b u v : ℕ) : Prop where
  rp : 0< r
  bp : 0< b
  paid : b∣d
  du : u∣d
  dv : v∣d
  pu : 0< u
  pv : 0< v
  uv : u.Coprime v
  left : u∣up r b
  right : v∣nextVal r b
  unit : v.Coprime (lo r b)

lemma Rule.base (g : Rule d r b u v) : u.Coprime (b*r^2) :=
  (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)).of_dvd_left g.left

lemma Rule.pos (g : Rule d r b u v) (j : Option Bool) : 0< form r b j := by
  have := g.rp
  have := g.bp
  rcases j with _|(_|_) <;> simp only [form,Option.elim_some,Option.elim_none,
    Bool.false_eq_true,ite_false,ite_true,up,nextVal] <;> positivity

#print axioms compare_dvd
#print axioms log_gain
#print axioms other
#print axioms away
#print axioms Rule.base
#print axioms Rule.pos
end
end SigmaSplitModuli

/-! Collect both prescribed divisors against a single payment for their joint support. -/

namespace SigmaSplitModuli
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear
open SigmaParallelGaps
open SigmaFork (Equation substitute pull_back)

variable {k u v x y a b d m r : ℕ} {P : FinPlace ℚ}

lemma cast_form (r b : ℕ) (j : Option Bool) : form (r:ℚ) b j=(form r b j:ℕ) := by
  rcases j with _|(_|_) <;> simp [form,up,nextVal]

lemma Rule.nz (g : Rule d r b u v) (j : Option Bool) : form (r:ℚ) b j≠0 := by
  rw [cast_form]
  exact_mod_cast (g.pos j).ne'

lemma Rule.nz_gain (g : Rule d r b u v) (j : Option Bool) : gain (r:ℚ) b j≠0 := by
  have w : (b:ℚ)≠0 := by exact_mod_cast g.bp.ne'
  have t : (r:ℚ)≠0 := by exact_mod_cast g.rp.ne'
  have u1 := g.bp
  rcases j with _|(_|_)
  · exact one_ne_zero
  · exact div_ne_zero (mul_ne_zero w (pow_ne_zero _ t)) (g.nz (some false))
  exact div_ne_zero (show lo (r:ℚ) b≠0 by unfold lo;positivity) (g.nz (some true))

lemma Rule.pick (g : Rule d r b u v) (P : FinPlace ℚ) :
    ∃ j, ord P ((u*v:ℕ):ℤ)≤ log (P.abv (gain (r:ℚ) b j)) ∧
      (P.abv (d:ℚ)=1 → P.abv (form (r:ℚ) b j)=1) := by
  have l := g.pu
  have t := g.pv
  have p := g.rp
  have w := g.bp
  rw [Nat.cast_mul,ord.mul _ (by omega : (u:ℤ)≠0) (by omega : (v:ℤ)≠0)]
  by_cases e : 0< ord P (u:ℤ)
  · refine ⟨some false,?_,fun h => (away e g.du h).elim⟩
    rw [other g.uv t e,add_zero]
    have a := log_gain g.left (by unfold up;positivity) (by positivity) g.base e
    push_cast [up] at a
    exact a
  by_cases f : 0< ord P (v:ℤ)
  · refine ⟨some true,?_,fun h => (away f g.dv h).elim⟩
    rw [other g.uv.symm l f,zero_add]
    have a := log_gain g.right (by unfold nextVal;positivity) (by unfold lo;positivity) g.unit f
    push_cast [lo,nextVal] at a
    exact a
  refine ⟨none,?_,unit_dvd _ g.paid⟩
  change _≤ log (P.abv 1)
  rw [map_one,Real.log_one]
  exact add_nonpos (le_of_not_gt e) (le_of_not_gt f)

#print axioms cast_form
#print axioms Rule.nz
#print axioms Rule.nz_gain
#print axioms Rule.pick
end
end SigmaSplitModuli

/-! Allow different moduli at different coordinates. A triangular system supplies the corresponding Jacobian. -/

namespace SigmaSplitModuli
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear
open SigmaParallelGaps
open SigmaFork (Equation substitute pull_back)

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [CharZero K]
variable {u v : I → ℕ} {d m : ℕ} {w : Option I → ℕ} {s t : I → Option I}

def src {T : Type} [One T] (t : I → Option I) (x : Option I → T) (j : I) :=
  (t j).elim 1 (fun i => x (some i))

def entries {T : Type} [CommSemiring T] (t : I → Option I) (x : Option I → T)
    (c : I → Option Bool) (j : Option I) :=
  j.elim (x none) fun i => form (src t x i) (x (some i)) (c i)

def factorProd {T : Type} [Field T] (t : I → Option I) (x : Option I → T)
    (c : I → Option Bool) := ∏ i,gain (src t x i) (x (some i)) (c i)

def castVec (w : Option I → ℕ) := fun j => (w j:ℚ)

omit [Fintype I] [LinearOrder I] in
lemma cast_src (t : I → Option I) (w : Option I → ℕ) (i : I) :
    src t (castVec w) i=(src t w i:ℕ) := by
  unfold src castVec
  cases t i <;> simp

lemma diff (δ : Derivation ℚ K K) {r b : K} (nz : b≠0) (h : δ r=0) (j : Option Bool) :
    ld δ (form r b j)=gain r b j*ld δ b := by
  rcases j with _|(_|_)
  · exact (one_mul _).symm
  · change ld δ (b*r^2+1)=b*r^2/(b*r^2+1)*ld δ b
    simp only [ld,map_add,δ.leibniz,δ.leibniz_pow,δ.map_one_eq_zero,nsmul_eq_mul,
      smul_eq_mul,h,mul_zero,add_zero,zero_add]
    rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
    field_simp
  change ld δ (nextVal r b)=lo r b/nextVal r b*ld δ b
  have e : δ (nextVal r b)=(r^2+r+1)*δ b := by
    unfold nextVal
    simp [δ.leibniz,δ.leibniz_pow,h]
  rw [ld,e,ld,lo]
  field_simp

theorem triangle {x : Option I → K} (B : Basis (Option I) K Ω[K⁄ℚ])
    (hb : ∀ j, B j=dlog ℚ (x j)) (before : Before t) (nz : ∀ j, x j≠0)
    (c : I → Option Bool) :
    B.det (fun j => dlog ℚ (entries t x c j))=factorProd t x c := by
  apply tri B _ _ (hb none).symm
  intro i j le
  let L := B.coord (some i)
  have z : L.compDer (D ℚ K) (src t x j)=0 := by
    unfold src
    cases e : t j with
    | none => exact (L.compDer (D ℚ K)).map_one_eq_zero
    | some k =>
      have ne := (lt_of_lt_of_le (before j k e) le).ne
      apply SigmaFork.kill_var L (nz (some k))
      rw [←hb]
      simp [L,Basis.coord_apply,ne]
  rw [hb (some j),coord_ld,coord_ld]
  exact diff _ (nz _) z _

#print axioms cast_src
#print axioms diff
#print axioms triangle
end
end SigmaSplitModuli

/-! Sum the local gains for all columns. Penalize the shared support only once at each place. -/

namespace SigmaSplitModuli
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear
open SigmaParallelGaps
open SigmaFork (Equation substitute pull_back)

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [CharZero K]
variable {u v : I → ℕ} {d m : ℕ} {w : Option I → ℕ} {s t : I → Option I}

def weight (u v : I → ℕ) := ∏ j,u j*v j

omit [LinearOrder I] in
lemma pay (data : ∀ i, Rule d (src t w i) (w (some i)) (u i) (v i))
    (root : w none∣d) (P : FinPlace ℚ) :
    ∃ c,ord P (weight u v:ℤ)-fee (d:ℚ) P.place ≤
      log (P.abv (factorProd t (castVec w) c))-penalty P.place (entries t (castVec w) c) := by
  choose c h using fun i => (data i).pick P
  refine ⟨c,sub_le_sub ?_ ?_⟩
  · unfold weight factorProd
    rw [ord_prod P (fun i => mul_pos (data i).pu (data i).pv),map_prod,Real.log_prod]
    · apply Finset.sum_le_sum
      intro i _
      rw [cast_src]
      exact (h i).1
    intro i _
    rw [cast_src]
    exact (P.abv.pos ((data i).nz_gain (c i))).ne'
  by_cases z : P.abv (d:ℚ)=1
  · apply le_trans _ (fee_nn ..)
    apply le_of_eq
    apply penalty_of_unit
    intro j
    cases j with
    | none => exact unit_dvd _ root z
    | some i =>
      rw [entries,Option.elim_some,cast_src]
      exact (h i).2 z
  rw [fee_eq (v:=P.place) z]
  exact penalty_le ..

omit [LinearOrder I] in
lemma pays (data : ∀ i, Rule d (src t w i) (w (some i)) (u i) (v i))
    (root : w none∣d) :
    Pays (entries t (castVec w)) (factorProd t (castVec w)) (benefit (weight u v) d 1) := by
  intro p
  cases p with
  | inf p =>
    refine ⟨fun _ => none,?_⟩
    have z : factorProd t (castVec w) (fun _ => none)=1 := by simp [factorProd,gain]
    unfold benefit
    rw [arch_eq (by exact (show (Place.inf p).IsInf from rfl)),
      ←Int.cast_natCast (R:=ℚ) (weight u v),inf_log,Int.cast_natCast,sub_self,zero_add,z]
    exact sub_le_sub_left (le_trans (penalty_le ..) (fee_nn ..)) _
  | fin p =>
    unfold benefit
    rw [arch_eq_zero (by exact (show ¬(Place.fin p).IsInf from by intro h;cases h)),
      zero_sub,map_one,Real.log_one,add_zero,←Int.cast_natCast (R:=ℚ) (weight u v)]
    exact pay data root p

#print axioms pay
#print axioms pays
end
end SigmaSplitModuli

/-! Transport both charts through the ultrafield homomorphism. -/

namespace SigmaSplitModuli
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear
open SigmaParallelGaps
open SigmaFork (Equation substitute pull_back)

variable {I K : Type} [Field K] {U₀ : Ultrafilter ℕ} {φ : K →+* U U₀}
variable {x : Option I → K} {t s : I → Option I} {w : ℕ → Option I → ℕ}

lemma carry_form {r b : K} {R B : ℕ → ℚ} (hr : φ r=liftQ U₀ R) (hb : φ b=liftQ U₀ B)
    (j : Option Bool) :
    φ (form r b j)=liftQ U₀ (fun i => form (R i) (B i) j) := by
  rcases j with _|(_|_)
  · exact hb
  · change φ (b*r^2+1)=liftQ U₀ (B*R^2+1)
    simp only [map_add,map_mul,map_pow,map_one,hb,hr]
  exact transport_point hr hb .next

lemma carry_gain {r b : K} {R B : ℕ → ℚ} (hr : φ r=liftQ U₀ R) (hb : φ b=liftQ U₀ B)
    (j : Option Bool) :
    φ (gain r b j)=liftQ U₀ (fun i => gain (R i) (B i) j) := by
  rcases j with _|(_|_)
  · change φ 1=liftQ U₀ 1
    simp
  · change φ (b*r^2/(b*r^2+1))=liftQ U₀ (B*R^2/(B*R^2+1))
    simp only [map_div₀,map_add,map_mul,map_pow,map_one,hb,hr,liftQ,mk_div]
  change φ (lo r b/nextVal r b)=liftQ U₀ (lo R B/nextVal R B)
  simp only [map_div₀,lo,nextVal,map_add,map_mul,map_pow,map_one,hb,hr,liftQ,mk_div]

variable (ev : ∀ j, φ (x j)=N U₀ (fun i => w i j))
include ev

lemma carry_src (t : I → Option I) (j : I) :
    φ (src t x j)=liftQ U₀ (fun i => src t (castVec (w i)) j) := by
  unfold src
  cases t j with
  | none =>
    change φ 1=liftQ U₀ 1
    simp
  | some l => exact ev (some l)

lemma carry_entries (t : I → Option I) (c : I → Option Bool) (j : Option I) :
    φ (entries t x c j)=liftQ U₀ (fun i => entries t (castVec (w i)) c j) := by
  rcases j with _|j
  · exact ev none
  exact carry_form (B:=fun i => (w i (some j):ℚ)) (carry_src ev t j) (ev _) _

lemma carry_det [Fintype I] (t : I → Option I) (c : I → Option Bool) :
    φ (factorProd t x c)=liftQ U₀ (fun i => factorProd t (castVec (w i)) c) := by
  have e : (fun i => factorProd t (castVec (w i)) c)=
      ∏ j, (fun i => gain (src t (castVec (w i)) j) (w i (some j):ℚ) (c j)) := by
    funext i
    rw [Finset.prod_apply]
    rfl
  rw [factorProd,map_prod,e,map_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact carry_gain (B:=fun i => (w i (some j):ℚ)) (carry_src ev t j) (ev _) _

#print axioms carry_form
#print axioms carry_gain
#print axioms carry_src
#print axioms carry_entries
#print axioms carry_det
end
end SigmaSplitModuli

/-! A short spread at infinity and large common divisors give a net saving. -/

namespace SigmaSplitModuli
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear
open SigmaParallelGaps
open SigmaFork (Equation substitute pull_back)

variable {I K : Type} [Field K] {U₀ : Ultrafilter ℕ} {φ : K →+* U U₀}
variable {x : Option I → K} {t s : I → Option I} {w : ℕ → Option I → ℕ}
variable [Fintype I] [LinearOrder I] [CharZero K]
variable {D₀ M : ℕ → ℕ} {U₁ V₁ : ℕ → I → ℕ}

structure Test (t s : I → Option I) (m : ℕ) (z : Option I → ℕ)
    (d : ℕ) (u v : I → ℕ) : Prop where
  level : 1≤ m
  pos : ∀ j,0< z j
  cap : ∀ j,z j≤ m^5
  dp : 0< d
  root : z none∣d
  first : Before t
  second : Before s
  inc : Increasing s z
  rule : ∀ j, Rule d (src t z j) (z (some j)) (u j) (v j)
  margin : m*(d*mass (gaps s z)) ≤ weight u v*mass z

variable (g : ∀ i, Test t s (M i) (w i) (D₀ i) (U₁ i) (V₁ i))
variable (ev : ∀ j, φ (x j)=N U₀ (fun i => w i j))
include g

omit [CharZero K] in
lemma win (i : ℕ) :
    log (M i:ℝ)≤ net s (w i) (weight (U₁ i) (V₁ i)) (D₀ i) :=
  SigmaParallelGaps.positive (g i).level
    (Finset.prod_pos (fun j _ => mul_pos ((g i).rule j).pu ((g i).rule j).pv))
    (g i).dp (g i).inc (g i).margin

include ev
lemma presented (B : Basis (Option I) K Ω[K⁄ℚ]) (hb : ∀ j, B j=dlog ℚ (x j)) :
    Presented φ B (fun i => entries t (castVec (w i))) (fun i => factorProd t (castVec (w i))) := by
  have nz (j : Option I) : x j≠0 :=
    (map_ne_zero φ).mp ((ev j).symm ▸ N_ne U₀ (y:=fun i => w i j) (fun i => (g i).pos j))
  refine ⟨?_,?_,entries t x,factorProd t x,carry_entries ev t,carry_det ev t,
    triangle B hb (g 0).first nz⟩
  · intro i c j
    rcases j with _|j
    · exact (show (w i none:ℚ)≠0 by exact_mod_cast ((g i).pos none).ne')
    rw [entries,Option.elim_some,cast_src]
    exact ((g i).rule j).nz _
  intro i c
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  rw [cast_src]
  exact ((g i).rule j).nz_gain _

#print axioms win
#print axioms presented
end
end SigmaSplitModuli

/-! The relative Jacobian inequality excludes full transcendence degree. -/

namespace SigmaSplitModuli
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear
open SigmaParallelGaps
open SigmaFork (Equation substitute pull_back)

variable {I K : Type} [Field K] {U₀ : Ultrafilter ℕ} {φ : K →+* U U₀}
variable {x : Option I → K} {t s : I → Option I} {w : ℕ → Option I → ℕ}
variable [Fintype I] [LinearOrder I] [CharZero K]
variable {D₀ M : ℕ → ℕ} {U₁ V₁ : ℕ → I → ℕ}

variable [Algebra.EssFiniteType ℚ K] {H : ℕ → ℝ}
variable (g : ∀ i, Test t s (M i) (w i) (D₀ i) (U₁ i) (V₁ i))
variable (ev : ∀ j, φ (x j)=N U₀ (fun i => w i j))
include g ev

lemma dependent (model : Model H φ) (hv : ∀ i, H i≤5*log (M i:ℝ))
    (gen : IntermediateField.adjoin ℚ (Set.range x)=⊤) :
    ¬AlgebraicIndependent ℚ x := by
  intro ai
  have full : ⊤≤ Submodule.span K (Set.range (dlog ℚ ∘ x)) := by
    rw [Set.range_comp,span_dlog_eq]
    exact (dSpan_eq_top.mpr (by rw [gen];exact top_unique (IntermediateField.le_acl _))).ge
  let B := Basis.mk (li_dlog_iff.mpr ai) full
  have hb (j) : B j=dlog ℚ (x j) := Basis.mk_apply _ _ j
  let ε : ℝ := 1/20
  have he : 0< ε := by unfold ε;positivity
  have bound := estimate (p:=w) (w:=fun i => weight (U₁ i) (V₁ i))
    (d:=D₀) (presented g ev B hb) model hb ev (fun i => (g i).pos) (g 0).second
    (fun i => (g i).inc) (fun i => (g i).dp)
    (fun i => pays (g i).rule (g i).root) he
  obtain ⟨i,⟨b,c⟩,p⟩ := ((bound.and ((Tiny.const model.lim (charge ℚ ℚ)) ε he)).and
    (model.lim.eventually (eventually_gt_atTop 0))).exists
  unfold ε at b c
  linarith only [b,c,p,win g i,hv i]

omit g ev in
theorem limit (tm : Tendsto M U₀ atTop)
    (a : ∀ i, Test t s (M i) (w i) (D₀ i) (U₁ i) (V₁ i)) :
    ∃ P : Equation I, P≠0 ∧ ∀ᶠ i in U₀, substitute P (w i)=0 := by
  let H := fun i => log ((M i^5:ℕ):ℝ)
  have tp : Tendsto (fun i => M i^5) U₀ atTop :=
    tendsto_atTop_mono (fun i => Nat.le_self_pow (by decide : 5≠0) (M i)) tm
  have hl : Tendsto H U₀ atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tp)
  have hv (i) : H i≤5*log (M i:ℝ) := by
    unfold H
    rw [Nat.cast_pow,Real.log_pow]
    norm_num
  have b (j : Option I) : N U₀ (fun i => w i j)∈small hl :=
    bounded_input hl (fun i => (a i).pos j)
      (fun i => log_le_nat ((a i).pos j) ((a i).cap j))
  obtain ⟨F,r,cz,fg,ψ,z,y,ez,ey,hf,gf⟩ :=
    makeModel hl (N U₀ (fun i => w i none)) (fun j => N U₀ (fun i => w i j))
      (b none) b
  have same : z=y none := ψ.injective (ez.trans (ey none).symm)
  rw [same,Set.insert_eq_of_mem (show y none∈Set.range y from ⟨none,rfl⟩)] at gf
  exact pull_back (φ:=ψ) (dependent a ey hf hv gf) ey

#print axioms dependent
#print axioms limit
end
end SigmaSplitModuli

/-! Diagonalize through all polynomials, allowing the divisors and the shared support to vary freely. -/

namespace SigmaSplitModuli
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear
open SigmaParallelGaps
open SigmaFork (Equation substitute pull_back)

variable {I K : Type} [Field K] {U₀ : Ultrafilter ℕ} {φ : K →+* U U₀}
variable {x : Option I → K} {t s : I → Option I} {w : ℕ → Option I → ℕ}
variable [Fintype I] [LinearOrder I] [CharZero K]
variable {D₀ M : ℕ → ℕ} {U₁ V₁ : ℕ → I → ℕ}

theorem uniform (t s : I → Option I) :
    ∃ P : Equation I, P≠0 ∧ ∃ L : ℕ, ∀ m> L, ∀ z d u v, Test t s m z d u v →
      substitute P z=0 := by
  obtain ⟨r,hr⟩ := exists_surjective_nat (Equation I)
  let good (i : ℕ) := (Finset.range (i+1)).filter (fun j => r j≠0)
  let p (i : ℕ) := ∏ j ∈ good i, r j
  have np (i : ℕ) : p i≠0 :=
    Finset.prod_ne_zero_iff.mpr fun _ hj => (Finset.mem_filter.mp hj).2
  by_contra! fail
  choose m big z d u₁ v₁ g missed using fun i : ℕ => fail (p i) (np i) i
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have tl : Tendsto (fun i : ℕ => i) (u : Filter ℕ) atTop := by
    change Filter.map id (u : Filter ℕ) ≤ (atTop : Filter ℕ)
    rw [Filter.map_id]
    exact Ultrafilter.of_le _
  have tm : Tendsto m u atTop := tendsto_atTop_mono (fun i => (big i).le) tl
  obtain ⟨P,nP,eq⟩ := limit tm g
  obtain ⟨j,rfl⟩ := hr P
  obtain ⟨i,w,l⟩ := (eq.and (tl.eventually (eventually_ge_atTop j))).exists
  have goodj : j∈good i := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le l),nP⟩
  apply missed i
  unfold substitute p
  rw [map_prod]
  exact Finset.prod_eq_zero goodj w

#print axioms uniform
end
end SigmaSplitModuli
