import SigmaUltralogAffineAll

/-! A sorted list of primes and full prime powers with padding one. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {A : Type} {v : A → ℕ} {p c u : ℕ → ℕ}
variable {k d t n r : ℕ}

abbrev Parameters (k d : ℕ) := Fin k × Fin d × Bool

def item (n j : ℕ) (b : Bool) : ℕ :=
  if h : j< n.primeFactors.card then
    let r := n.primeFactors.orderEmbOfFin rfl ⟨j,h⟩
    if b then r^n.factorization r else r
  else 1

def catalog (k d : ℕ) (c : ℕ → ℕ) (j : Parameters k d) : ℕ :=
  item (c j.1.val) j.2.1.val j.2.2

lemma item_dvd (n j : ℕ) (b : Bool) : item n j b ∣ n := by
  unfold item
  split
  next h =>
    have z := n.primeFactors.orderEmbOfFin_mem rfl ⟨j,h⟩
    cases b
    · exact Nat.dvd_of_mem_primeFactors z
    · exact Nat.ordProj_dvd _ _
  exact one_dvd _

def Lists (v : A → ℕ) (n : ℕ) :=
  ∀ r∈n.primeFactors, (∃ j, v j=r) ∧ ∃ j, v j=r^n.factorization r

lemma lists_catalog {i : ℕ} (hi : i< k) (small : (c i).primeFactors.card≤ d) :
    Lists (catalog k d c) (c i) := by
  intro r hr
  have z : r∈Set.range ((c i).primeFactors.orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]
    exact hr
  obtain ⟨j,hj⟩ := z
  have y := j.isLt.trans_le small
  refine ⟨⟨(⟨i,hi⟩,⟨j.val,y⟩,false),?_⟩,⟨(⟨i,hi⟩,⟨j.val,y⟩,true),?_⟩⟩ <;>
    simp [catalog,item,j.isLt,hj]

#print axioms item_dvd
#print axioms lists_catalog
end
end SigmaUltralog

/-! Three operations in depth suffice for the divisor sum of a listed prime power. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {A : Type} {v : A → ℕ} {p c u : ℕ → ℕ}
variable {k d t n r : ℕ}

lemma Lists.part (h : Lists v n) (hr : r∈n.primeFactors) :
    Built v 0 (r^n.factorization r) := by
  obtain ⟨j,e⟩ := (h r hr).2
  rw [←e]
  exact .input _ _ _

lemma Lists.divisor (h : Lists v n) (hr : r∈n.primeFactors) :
    Built v 3 (σ 1 (r^n.factorization r)) := by
  have pr := Nat.prime_of_mem_primeFactors hr
  obtain ⟨j,e⟩ := (h r hr).1
  have x : Built v 0 r := e ▸ Built.input v 0 j
  have b := (h.part hr).mul x
  have l := Nat.mul_pos (pow_pos pr.pos (n.factorization r)) pr.pos
  have g := b.sub (.one _ _) l
  have a := (x.sub (.one _ _) pr.pos).up
  apply g.div a (Nat.sub_pos_of_lt pr.one_lt)
  rw [sigma_one_apply_prime_pow pr,geom_sum_mul_of_one_le pr.pos,pow_succ]

lemma Lists.number (h : Lists v n) (hn : 0< n) (l : n.primeFactors.card≤ d) :
    Built v (3+d) n := by
  have a := Built.prod (v:=v) (d:=0) n.primeFactors (fun r => r^n.factorization r)
    (fun _ hr => h.part hr)
  rw [←Nat.prod_primeFactors_pow_factorization hn.ne'] at a
  exact a.extend (by omega)

lemma Lists.sigma (h : Lists v n) (hn : 0< n) (l : n.primeFactors.card≤ d) :
    Built v (3+d) (σ 1 n) := by
  have a := Built.prod (v:=v) (d:=3) n.primeFactors (fun r => σ 1 (r^n.factorization r))
    (fun _ hr => h.divisor hr)
  have w := isMultiplicative_sigma (k:=1)
  rw [Nat.prod_primeFactors_pow_factorization hn.ne',
    w.map_prod (fun r => r^n.factorization r) n.primeFactors (fun _ hi _ hj ne =>
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
        (Nat.prime_of_mem_primeFactors hj)).mpr ne).pow _ _)]
  exact a.extend (by omega)

#print axioms Lists.divisor
#print axioms Lists.number
#print axioms Lists.sigma
end
end SigmaUltralog

/-! Switching at a divisor of the denominator of the reduced rational slope. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {A I K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {x w s y d : ℕ}

structure Reduced (x s y w : ℕ) (q : A → ℕ) : Prop where
  xp : 0< x
  sp : 0< s
  yp : 0< y
  qp : ∀ j, 0< q j
  frac : ∃ a b : ℕ, 0< a ∧ 0< b ∧ a*y=b*(s*x) ∧ w ∣ b ∧ w.Coprime a

variable [Fintype A] {q : A → ℕ}

lemma Reduced.bound [Finite I] (g : Reduced x s y w q) (m : I → A)
    (L : ℝ) (h : ∀ sel : Place ℚ → Bool, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (slopes x s y (sel v))) - penalty v (marks x y q m (sel v))) ≤ L) :
    bill x w q ≤ L := by
  have xp := g.xp
  have yp := g.yp
  have sp := g.sp
  obtain ⟨a,b,ap,bp,eq,dv,co⟩ := g.frac
  have wp := Nat.pos_of_dvd_of_pos dv bp
  have pp : 0<∏ j, q j := Finset.prod_pos (fun j _ => g.qp j)
  apply benefit_bound (marks x y q m) (slopes x s y) _
    (show 0< supportCost x w q from Nat.mul_pos wp (Nat.mul_pos xp pp)) _ L h
  · intro k i
    cases i with
    | none => cases k <;> simp only [marks,chart,Option.elim_none,side] <;> positivity
    | some i => change (q (m i):ℚ)≠0; exact_mod_cast (g.qp _).ne'
  · intro v
    refine two_choices _ _ (x:=a) (y:=b) ?_ ?_ dv co
      ap bp (dvd_mul_right ..) ?_ v
    · simp only [slopes,side]
      positivity
    · simp only [slopes,side]
      field_simp
      have e : (a:ℚ)*y=b*(s*x : ℚ) := by exact_mod_cast eq
      linear_combination -e
    intro v hv i
    cases i with
    | none =>
      change v.abv (x:ℚ)=1
      exact unit_dvd v (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) hv
    | some i =>
      change v.abv (q (m i):ℚ)=1
      have dv : q (m i) ∣ ∏ j, q j := Finset.dvd_prod_of_mem _ (Finset.mem_univ (m i))
      exact unit_dvd v (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dv _) _) hv

#print axioms Reduced.bound
end
end SigmaUltralog

/-! A bounded-depth affine estimate after cancellation of a common divisor. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

section

variable {A I K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {φ : K →+* U u} {z : K} {a : A → K} {m : I → A}
variable {b : Basis (Option I) K Ω[K⁄ℚ]}

variable [Fintype A] [Fintype I] [DecidableEq I]
variable {X S Y W T : ℕ → ℕ} {q : ℕ → A → ℕ}
theorem compare_reduced [Algebra.EssFiniteType ℚ K] (model : Model H φ)
    (r : Frame z a m b) {s c : K} (ps : s∈IntermediateField.adjoin ℚ (Set.range a))
    (pc : c∈IntermediateField.adjoin ℚ (Set.range a)) {y : K} (py : y=s*z+c)
    (g : ∀ i, Reduced (X i) (S i) (Y i) (W i) (q i))
    (ex : φ z=N u X) (es : φ s=N u S) (ey : φ y=N u Y)
    (ea : ∀ j, φ (a j)=Z u q j) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in u, bill (X i) (W i) (q i) ≤ charge ℚ ℚ + ε*H i := by
  let f (k : Bool) := chart a m (side z y k)
  let J := side (1/z) (s/y)
  have xn : z≠0 := (map_ne_zero φ).mp (ex ▸ N_ne u fun i => (g i).xp)
  have sn : s≠0 := (map_ne_zero φ).mp (es ▸ N_ne u fun i => (g i).sp)
  have yn : y≠0 := (map_ne_zero φ).mp (ey ▸ N_ne u fun i => (g i).yp)
  have hf (k l) : f k l≠0 := by
    cases l with
    | none => cases k
              · exact xn
              exact yn
    | some l => exact r.nz l
  have hj (k) : J k≠0 := by
    cases k
    · exact div_ne_zero one_ne_zero xn
    exact div_ne_zero sn yn
  have ht := fun z => mem_bddHeight.mp (model.ht z)
  have hd : ∃ l : ℕ, ∀ _ : ℕ, finrank ℚ ℚ ≤ l := ⟨_,fun _ => le_rfl⟩
  have bound := relativeJacobianBound (F:=fun _ => ℚ) (E:=fun _ => ℚ)
    (eval_quot φ) hd model.lim (cheap_Q model.lim) ht b f hf J (field_jac r ps pc py) hj he
  have ev : ∀ᶠ i in u, ∀ k, slopes (X i) (S i) (Y i) k=(φ (J k)).rep i :=
    eventually_all.mpr fun j => mk_eq_iff.mp (pair_transport ex es ey j).symm
  have ef : ∀ᶠ i in u, ∀ k l, marks (X i) (Y i) (q i) m k l=(φ (f k l)).rep i := by
    apply eventually_all.mpr
    intro k
    apply eventually_all.mpr
    intro l
    cases l with
    | none =>
      cases k
      · exact mk_eq_iff.mp ex.symm
      exact mk_eq_iff.mp ey.symm
    | some l => exact mk_eq_iff.mp (ea (m l)).symm
  filter_upwards [ev,ef,bound] with i aj ax h
  apply (g i).bound m
  intro sel
  simpa only [←aj,←ax] using h sel


end

variable {A : Type} [Fintype A]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}
variable {X S Y W T : ℕ → ℕ} {q : ℕ → A → ℕ}

theorem limit_reduced (hl : Tendsto H u atTop) {d : ℕ}
    (ps : ∀ i, Built (q i) d (S i)) (pt : ∀ i, Built (q i) d (T i))
    (py : ∀ i, Y i=S i*X i+T i)
    (g : ∀ i, Reduced (X i) (S i) (Y i) (W i) (q i))
    (hX : ∀ i, log (X i:ℝ)≤ H i)
    (hq : ∀ i j, log (q i j:ℝ)≤ H i)
    (avoid : ∀ R : Family A, ∀ᶠ i in u, ¬cuts R (X i:ℚ) (fun j => (q i j:ℚ))) :
    Tiny u H (fun i => bill (X i) (W i) (q i)) := by
  obtain ⟨K,f,cz,fg,φ,z,a,ex,ea,model,gen⟩ := makeModel hl (N u X) (Z u q)
    (bounded_input hl (fun i => (g i).xp) hX)
    (fun j => bounded_input hl (X:=fun i => q i j) (fun i => (g i).qp j) (fun i => hq i j))
  obtain ⟨I,fi,m,b,r⟩ := frame z a (independent_input φ z a X q ex ea avoid) gen
  obtain ⟨s,hs,es⟩ := Built.represent φ a ea ps
  obtain ⟨c,hc,ec⟩ := Built.represent φ a ea pt
  have ey : φ (s*z+c)=N u Y := by
    rw [map_add,map_mul,es,ex,ec,←N_mul,←N_add]
    exact congrArg (N u) (funext fun i => (py i).symm)
  intro ε he
  have h : 0< ε/2 := by positivity
  have v := compare_reduced model r hs hc rfl g ex es ey ea h
  filter_upwards [v,(Tiny.const hl (charge ℚ ℚ)) _ h] with i hv hi
  linarith


theorem finite_reduced (A : Type) [Fintype A] (d : ℕ) {t : ℕ} (tp : 0< t) :
    ∃ B : Finset (Family A), ∃ b : ℕ, ∀ M> b, ∀ (x s c y w : ℕ) (a : A → ℕ),
      Built a d s → Built a d c → y=s*x+c →
      Reduced x s y w a → x≤ M → (∀ j, a j≤ M) →
      w^t ≤ M*rad (supportCost x w a)^t ∨ hit B x a := by
  obtain ⟨f,hf⟩ := enumerate A
  by_contra! fail
  choose M hi X S T Y W q ps pt py g hX hq bad no using
    fun i : ℕ => fail ((Finset.range (i+1)).image f) i
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have tl : Tendsto (fun i : ℕ => i) (u : Filter ℕ) atTop := by
    change Filter.map id (u : Filter ℕ) ≤ (atTop : Filter ℕ)
    rw [Filter.map_id]
    exact Ultrafilter.of_le _
  have tM : Tendsto M u atTop := tendsto_atTop_mono (fun i => (hi i).le) tl
  have hl : Tendsto (fun i => log (M i:ℝ)) u atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tM)
  have avoid (R : Family A) : ∀ᶠ i in u, ¬cuts R (X i:ℚ) (fun j => (q i j:ℚ)) := by
    obtain ⟨j,rfl⟩ := hf R
    filter_upwards [tl.eventually (eventually_ge_atTop j)] with i ji v
    exact no i ⟨f j,Finset.mem_image_of_mem _ (Finset.mem_range.mpr
      (Nat.lt_succ_of_le ji)),v⟩
  have tiny := limit_reduced hl ps pt py g
    (fun i => log_le_nat (g i).xp (hX i))
    (fun i j => log_le_nat ((g i).qp j) (hq i j)) avoid
  have z := tiny.mul hl (by positivity : 0≤ (t:ℝ))
  obtain ⟨i,li,lp⟩ := ((z (1/2) (by norm_num)).and (hl.eventually (eventually_gt_atTop 0))).exists
  have high := bill_large (show 0< M i by have := hi i; omega) (bad i)
  linarith


theorem reduced_affine (A : Type) [Fintype A] (d : ℕ) {t : ℕ} (tp : 0< t) :
    ∃ B : Finset (Family A), ∀ (M x s c y w : ℕ) (a : A → ℕ),
      Built a d s → Built a d c → y=s*x+c →
      Reduced x s y w a → x≤ M → (∀ j, a j≤ M) →
      w^t ≤ M*rad (supportCost x w a)^t ∨ hit B x a := by
  obtain ⟨F,b,h⟩ := finite_reduced A d tp
  refine ⟨F ∪ (Finset.range (b+1)).image (pin A),?_⟩
  intro M x s c y w a ps pt py g hx ha
  by_cases big : b< M
  · rcases h M big x s c y w a ps pt py g hx ha with small|⟨R,r,cut⟩
    · exact Or.inl small
    exact Or.inr ⟨R,Finset.mem_union_left _ r,cut⟩
  exact Or.inr ⟨pin A x,Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))),pin_cuts _ _⟩

#print axioms compare_reduced
#print axioms reduced_affine
end
end SigmaUltralog

/-! The cost of shared factors is their exact greatest common divisor, with multiplicity. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {A : Type} {v : A → ℕ} {p c u : ℕ → ℕ}
variable {k d t n r : ℕ}

lemma reduce_mark {s x y w : ℕ} (xp : 0< x) (sp : 0< s) (yp : 0< y)
    (hv : ∀ j, 0< v j) (dv : w ∣ y) :
    Reduced x s y (w / w.gcd (s*x)) v := by
  let g := w.gcd (s*x)
  have wp := Nat.pos_of_dvd_of_pos dv yp
  have dp := Nat.mul_pos sp xp
  have gp : 0< g := Nat.gcd_pos_of_pos_left _ wp
  have gd : g∣ s*x := Nat.gcd_dvd_right _ _
  have gy : g∣ y := (Nat.gcd_dvd_left _ _).trans dv
  refine ⟨xp,sp,yp,hv,s*x/g,y/g,Nat.div_pos (Nat.gcd_le_right _ dp) gp,
    Nat.div_pos (Nat.le_of_dvd yp gy) gp,?_,?_,Nat.coprime_div_gcd_div_gcd gp⟩
  · apply Nat.eq_of_mul_eq_mul_left gp
    rw [←mul_assoc,Nat.mul_div_cancel' gd,←mul_assoc,Nat.mul_div_cancel' gy,mul_comm]
  apply Nat.dvd_of_mul_dvd_mul_left gp
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),Nat.mul_div_cancel' gy]

def net (w a : ℕ) := w / w.gcd a

theorem word_reduced (A : Type) [Fintype A] (d k : ℕ) (tp : 0< t) :
    ∃ B : Finset (Family A), ∀ (M w : ℕ) (v : A → ℕ) (p c s : ℕ → ℕ),
      Piece v d k p c s → 0< p 0 → (∀ j, 0< v j) →
      w ∣ downstream c k*p k → p 0≤ M → (∀ j, v j≤ M) →
      let a := source s k*p 0
      w^t ≤ M*(w.gcd a)^t*rad (supportCost (p 0) (net w a) v)^t ∨ hit B (p 0) v := by
  obtain ⟨B,z⟩ := reduced_affine A (d+3*k) tp
  refine ⟨B,?_⟩
  intro M w v p c s h hp hv dv hx ht
  obtain ⟨C,g,e⟩ := h.linear
  have hpos : 0< downstream c k*p k := by
    rw [e]
    exact Nat.add_pos_left (Nat.mul_pos h.pos hp) _
  have r := z M (p 0) _ _ _ _ v h.slope g e (reduce_mark hp h.pos hpos hv dv) hx ht
  apply r.imp_left
  intro le
  have u := Nat.mul_le_mul_left (w.gcd (source s k*p 0) ^ t) le
  rw [←mul_pow,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),←mul_assoc,mul_comm _ M] at u
  exact u

#print axioms reduce_mark
#print axioms word_reduced
end
end SigmaUltralog

/-! Proper divisor sum rows with unrestricted valuations in the cofactor. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {A : Type} {v : A → ℕ} {p c u : ℕ → ℕ}
variable {k d t n r : ℕ}

structure SimpleRows (k d : ℕ) (p c : ℕ → ℕ) : Prop where
  pp : ∀ i≤ k, 0< p i
  cp : ∀ i≤ k, 0< c i
  prime : ∀ i< k, (p i).Prime
  co : ∀ i< k, (c i).Coprime (p i)
  count : ∀ i< k, (c i).primeFactors.card≤ d
  step : ∀ i< k, c (i+1)*p (i+1)+1=σ 1 (c i*p i)

def sums (c : ℕ → ℕ) (i : ℕ) := σ 1 (c i)

lemma SimpleRows.word (h : SimpleRows k d p c) :
    Piece (catalog k d c) (3+d) k p c (sums c) := by
  refine ⟨fun i hi => sigma_pos 1 _ (h.cp i hi.le).ne',?_,?_,?_⟩
  · exact fun i hi => (lists_catalog hi (h.count i hi)).number (h.cp i hi.le) (h.count i hi)
  · exact fun i hi => (lists_catalog hi (h.count i hi)).sigma (h.cp i hi.le) (h.count i hi)
  intro i hi
  rw [h.step i hi,isMultiplicative_sigma.map_mul_of_coprime (h.co i hi),
    show σ 1 (p i)=p i+1 from by
      simpa [sum_range_succ,add_comm] using (show σ 1 (p i^1)=∑ j∈range (1+1),p i^j from
        sigma_one_apply_prime_pow (h.prime i hi))]
  rfl

lemma SimpleRows.bound (h : SimpleRows k d p c) {i : ℕ} (hi : i≤ k) :
    c i*p i≤ c k*p k := by
  induction hi using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ i l ih =>
    have a := (h.prime i l).one_lt.trans_le (Nat.le_mul_of_pos_left _ (h.cp i l.le))
    have z := sigma_ge a
    rw [←h.step i l] at z
    exact (Nat.le_of_succ_le_succ z).trans ih

lemma SimpleRows.params (h : SimpleRows k d p c) (j : Parameters k d) :
    0< catalog k d c j ∧ catalog k d c j≤ c k*p k := by
  have i := j.1.isLt.le
  have dv : catalog k d c j ∣ c j.1.val := item_dvd _ _ _
  exact ⟨Nat.pos_of_dvd_of_pos dv (h.cp _ i),
    (Nat.le_of_dvd (h.cp _ i) dv).trans
      ((Nat.le_mul_of_pos_right _ (h.pp _ i)).trans (h.bound i))⟩

#print axioms SimpleRows.word
#print axioms SimpleRows.params
end
end SigmaUltralog

/-! A single radical for every cofactor in the block, counting repeated primes only once. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {A : Type} {v : A → ℕ} {p c u : ℕ → ℕ}
variable {k d t n r : ℕ}

def overlap (k : ℕ) (p c : ℕ → ℕ) :=
  (downstream c k).gcd (source (sums c) k*p 0)

lemma lower_rad {a b : ℕ} (bp : 0< b) (h : rad a ∣ b) : rad a≤ rad b := by
  apply Nat.le_of_dvd (Nat.radical_pos _)
  rw [rad,Nat.radical_dvd_iff (Nat.radical_pos _).ne',Nat.primeFactors_radical]
  exact (Nat.radical_dvd_iff bp.ne').mp h

lemma SimpleRows.joint (h : SimpleRows k d p c) {w : ℕ} (dw : w∣downstream c k) :
    rad (supportCost (p 0) w (catalog k d c))≤ rad (p 0*∏ i∈range (k+1),c i) := by
  have cp : 0< ∏ i∈range (k+1),c i :=
    prod_pos fun i hi => h.cp i (Nat.le_of_lt_succ (mem_range.mp hi))
  have xp := h.pp _ (Nat.zero_le _)
  apply lower_rad (Nat.mul_pos xp cp)
  apply rad_cover xp cp
  · rw [range_shift]
    exact (dw.trans (dvd_mul_left _ _)).trans (dvd_pow (dvd_refl _) (by decide : 2≠0))
  intro j
  have e : catalog k d c j ∣ c j.1.val := item_dvd _ _ _
  exact (e.trans (dvd_prod_of_mem c (mem_range.mpr (Nat.lt_succ_of_le j.1.isLt.le)))).trans
    (dvd_pow (dvd_refl _) (by decide : 2≠0))

theorem catalog_bound (k d : ℕ) (tp : 0< t) :
    ∃ B : Finset (Family (Parameters k d)), ∀ p c : ℕ → ℕ, SimpleRows k d p c →
      downstream c k^t ≤ c k*p k*overlap k p c^t * rad (p 0*∏ i∈range (k+1),c i)^t ∨
        hit B (p 0) (catalog k d c) := by
  obtain ⟨B,z⟩ := word_reduced (Parameters k d) (3+d) k tp
  refine ⟨B,?_⟩
  intro p c h
  have zero := Nat.zero_le k
  have r := z (c k*p k) (downstream c k) _ _ _ _ h.word (h.pp _ zero)
    (fun j => (h.params j).1) (dvd_mul_right _ _)
    ((Nat.le_mul_of_pos_left _ (h.cp _ zero)).trans (h.bound zero)) (fun j => (h.params j).2)
  apply r.imp_left
  intro le
  exact le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (h.joint (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))) _))

#print axioms SimpleRows.joint
#print axioms catalog_bound
end
end SigmaUltralog

/-! A product estimate for arbitrary squares with a bounded number of distinct prime divisors per row. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {A : Type} {v : A → ℕ} {p c u : ℕ → ℕ}
variable {k d t n r : ℕ}

def squared (u : ℕ → ℕ) (i : ℕ) := u i^2

lemma square_rad {x D : ℕ} (xp : 0< x) (dp : 0< D) : rad (x*D^2)≤ x*D := by
  have u := mul_pos xp dp
  apply Nat.le_of_dvd u
  rw [rad,Nat.radical_dvd_iff u.ne']
  intro r hr
  have pr := Nat.prime_of_mem_primeFactors hr
  apply Nat.mem_primeFactors.mpr
  refine ⟨pr,?_,u.ne'⟩
  rcases pr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hr) with h|h
  · exact dvd_mul_of_dvd_left h _
  exact dvd_mul_of_dvd_right (pr.dvd_of_dvd_pow h) _

lemma pull_square {x a D M : ℕ} (dp : 0< D)
    (h : (D^2)^t ≤ M*(x*(a*D))^t) : (a*D)^t≤ M*(x*a^2)^t := by
  have r : D^t ≤ M*(x*a)^t := by
    apply Nat.le_of_mul_le_mul_right _ (show 0< D^t by positivity)
    simpa only [pow_two,mul_pow,mul_assoc] using h
  calc
    _ = a^t*D^t := mul_pow _ _ _
    _ ≤ a^t*(M*(x*a)^t) := Nat.mul_le_mul_left _ r
    _ = _ := by rw [pow_two,mul_pow,mul_pow]; ring

theorem catalog_square (k d : ℕ) (tp : 0< t) :
    ∃ B : Finset (Family (Parameters k d)), ∀ p u : ℕ → ℕ, SimpleRows k d p (squared u) →
      (∏ i∈range (k+1),u i)^t ≤ entry p u k*overlap k p (squared u)^t*(entry p u 0)^t ∨
        hit B (p 0) (catalog k d (squared u)) := by
  obtain ⟨B,z⟩ := catalog_bound k d tp
  refine ⟨B,?_⟩
  intro p u h
  have a (i) (hi : i≤ k) : 0< u i := by
    by_contra! l
    have b := h.cp i hi
    simp [squared,Nat.eq_zero_of_le_zero l] at b
  have dp : 0< downstream u k := prod_pos fun i hi => a _ (mem_range.mp hi)
  have ep : 0< ∏ i∈range (k+1),u i := prod_pos fun i hi => a _ (Nat.le_of_lt_succ (mem_range.mp hi))
  apply (z p _ h).imp_left
  intro le
  have r : downstream (squared u) k=downstream u k^2 := by simp only [squared,downstream,prod_pow]
  rw [r,show (∏ i∈range (k+1),squared u i)=(∏ i∈range (k+1),u i)^2 by
    simp only [squared,prod_pow]] at le
  have b := le.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (square_rad (h.pp _ (Nat.zero_le _)) ep) _))
  rw [range_shift] at b ⊢
  rw [show entry p u 0=p 0*u 0^2 by rw [entry,mul_comm]]
  exact pull_square dp b

#print axioms catalog_square
end
end SigmaUltralog

/-! Third cyclotomic factors of the divisor sum of a squarefree base squared. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {A : Type} {v : A → ℕ} {p c u : ℕ → ℕ}
variable {k d t n r : ℕ}

lemma squarefree_sigma (h : Squarefree n) :
    σ 1 (n^2) = ∏ q∈n.primeFactors,phi3 q := by
  have e : n^2=∏ q∈n.primeFactors,q^2 := by
    rw [prod_pow,Nat.prod_primeFactors_of_squarefree h]
  rw [e,isMultiplicative_sigma.map_prod (fun q => q^2) n.primeFactors (fun _ hi _ hj ne =>
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
        (Nat.prime_of_mem_primeFactors hj)).mpr ne).pow _ _)]
  exact prod_congr rfl fun q hq => phi3_sigma (Nat.prime_of_mem_primeFactors hq)

lemma avoid_one (h : Squarefree n) (clean : ¬3 ∣ σ 1 (n^2)) (hr : r∈n.primeFactors) :
    r%3≠1 := by
  intro g
  apply clean
  rw [squarefree_sigma h]
  apply dvd_trans _ (dvd_prod_of_mem phi3 hr)
  apply Nat.dvd_of_mod_eq_zero
  rw [phi3,Nat.add_mod,Nat.add_mod (r^2),Nat.pow_mod,g]

lemma avoid_cross {m : ℕ} (h : Squarefree n) (hn : ¬3 ∣ σ 1 (n^2))
    (g : Squarefree m) (hm : ¬3 ∣ σ 1 (m^2)) : (n^2).Coprime (σ 1 (m^2)) := by
  apply Nat.Coprime.pow_left
  apply Nat.coprime_of_dvd
  intro r pr dv
  have a := avoid_one h hn (Nat.mem_primeFactors.mpr ⟨pr,dv,h.ne_zero⟩)
  by_cases z : r%3=0
  · have := (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero z)
    rw [show r=3 by omega]
    exact hm
  apply pr.coprime_iff_not_dvd.mp
  rw [squarefree_sigma g]
  exact Nat.Coprime.prod_right fun q _ => phi3_clean pr (by omega) q

#print axioms squarefree_sigma
#print axioms avoid_one
#print axioms avoid_cross
end
end SigmaUltralog

/-! The common divisor vanishes from the estimate on squarefree-root rows in the residue class one. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {A : Type} {v : A → ℕ} {p c u : ℕ → ℕ}
variable {k d t n r : ℕ}

structure Chain (k d : ℕ) (p u : ℕ → ℕ) : Prop where
  rows : SimpleRows k d p (squared u)
  sq : ∀ i≤ k, Squarefree (u i)
  prime : (p 0).Prime
  rem : p 0%3=1
  clean : ∀ i≤ k, ¬3 ∣ σ 1 (u i^2)

lemma chain_of_rows (h : SimpleRows (k+1) d p (squared u))
    (sq : ∀ i≤ k, Squarefree (u i)) (pm : ∀ i≤ k+1, p i%3=1) :
    Chain k d p u := by
  refine ⟨⟨fun i a => h.pp _ (by omega),fun i a => h.cp _ (by omega),
    fun i a => h.prime _ (by omega),fun i a => h.co _ (by omega),
    fun i a => h.count _ (by omega),fun i a => h.step _ (by omega)⟩,sq,
    h.prime 0 (by omega),pm 0 (by omega),?_⟩
  intro i hi dv
  have l := Nat.lt_succ_of_le hi
  have g := h.step i l
  rw [isMultiplicative_sigma.map_mul_of_coprime (h.co i l)] at g
  have b := congrArg (·%3) g
  rw [squared,squared,Nat.add_mod,Nat.mul_mod,pm (i+1) l,Nat.pow_mod,
    Nat.mul_mod (σ 1 _),Nat.mod_eq_zero_of_dvd dv,zero_mul,Nat.zero_mod] at b
  have a := Nat.mod_lt (u (i+1)) (by decide : 0<3)
  interval_cases e : u (i+1)%3 <;> norm_num [e] at b

lemma Chain.no_overlap (h : Chain k d p u) : overlap k p (squared u)=1 := by
  apply Nat.Coprime.gcd_eq_one
  apply Nat.Coprime.prod_left
  intro i hi
  have l : i+1≤ k := mem_range.mp hi
  apply Nat.Coprime.mul_right
  · apply Nat.Coprime.prod_right
    intro j hj
    have a := (mem_range.mp hj).le
    exact avoid_cross (h.sq _ l) (h.clean _ l) (h.sq _ a) (h.clean _ a)
  apply Nat.Coprime.pow_left
  apply Nat.Coprime.symm
  apply h.prime.coprime_iff_not_dvd.mpr
  intro dv
  exact avoid_one (h.sq _ l) (h.clean _ l)
    (Nat.mem_primeFactors.mpr ⟨h.prime,dv,(h.sq _ l).ne_zero⟩) h.rem

theorem chain_bound (k d : ℕ) (tp : 0< t) :
    ∃ B : Finset (Family (Parameters k d)), ∀ p u : ℕ → ℕ, Chain k d p u →
      (∏ i∈range (k+1),u i)^t ≤ entry p u k*(entry p u 0)^t ∨
        hit B (p 0) (catalog k d (squared u)) := by
  obtain ⟨B,z⟩ := catalog_square k d tp
  refine ⟨B,?_⟩
  intro p u h
  simpa only [h.no_overlap,one_pow,mul_one] using z p u h.rows

#print axioms chain_of_rows
#print axioms Chain.no_overlap
#print axioms chain_bound
end
end SigmaUltralog

/-! A polynomial threshold on the product alone, without a bound at any individual time. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {A : Type} {v : A → ℕ} {p c u : ℕ → ℕ}
variable {k d t n r : ℕ}

lemma SimpleRows.truncate (h : SimpleRows k d p c) {l : ℕ} (le : l≤ k) :
    SimpleRows l d p c :=
  ⟨fun i hi => h.pp i (hi.trans le),fun i hi => h.cp i (hi.trans le),
    fun i hi => h.prime i (hi.trans_le le),fun i hi => h.co i (hi.trans_le le),
    fun i hi => h.count i (hi.trans_le le),fun i hi => h.step i (hi.trans_le le)⟩

lemma SimpleRows.size (h : SimpleRows k d p c) : c k*p k ≤ (c 0*p 0)^(2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have le := ih (h.truncate (Nat.le_succ k))
    have a := sigma_le (c k*p k)
    rw [←h.step k (Nat.lt_succ_self k)] at a
    rw [pow_succ,pow_mul]
    exact (Nat.le_of_succ_le a).trans (Nat.pow_le_pow_left le _)

lemma impossible_large {x y z a : ℕ} (xp : 1< x) (lim : z≤ x^(2^k))
    (large : x^(a+1)≤ y^a)
    (small : y^(a*(2^k+1))≤ z*x^(a*(2^k+1))) : False := by
  have hi := Nat.pow_le_pow_left large (2^k+1)
  rw [←pow_mul,←pow_mul] at hi
  have low := (hi.trans small).trans (Nat.mul_le_mul_right _ lim)
  rw [←pow_add] at low
  have lt : 2^k+a*(2^k+1)< (a+1)*(2^k+1) := by
    rw [add_mul,one_mul]
    omega
  exact (Nat.pow_lt_pow_right xp lt).not_ge low

theorem chain_force (k d : ℕ) {a : ℕ} (ap : 0< a) :
    ∃ B : Finset (Family (Parameters k d)), ∀ p u : ℕ → ℕ, Chain k d p u →
      entry p u 0^(a+1) ≤ (∏ i∈range (k+1),u i)^a →
      hit B (p 0) (catalog k d (squared u)) := by
  obtain ⟨B,z⟩ := chain_bound k d (Nat.mul_pos ap (Nat.succ_pos (2^k)))
  refine ⟨B,?_⟩
  intro p u h big
  have xp : 1< entry p u 0 :=
    h.prime.one_lt.trans_le (Nat.le_mul_of_pos_left _ (h.rows.cp 0 (Nat.zero_le k)))
  exact (z p u h).resolve_left (impossible_large xp h.rows.size big)

#print axioms SimpleRows.size
#print axioms chain_force
end
end SigmaUltralog

/-! Canonical prime and square root for a nonsquare cubefree row under the unitary-divisor condition. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {A : Type} {v : A → ℕ} {p c u : ℕ → ℕ}
variable {k d t n r : ℕ}

open SigmaVojta.Orbit

def cubeFree (n : ℕ) := ∀ q : ℕ, n.factorization q≤2
def rootOf (n : ℕ) := n / rad n
def primeOf (n : ℕ) := n / (rootOf n)^2

lemma split_rad {a b : ℕ} (pr : a.Prime) (sq : Squarefree b) (co : a.Coprime b) :
    rad (a*b^2)=a*b ∧ (a*b^2).primeFactors.card=b.primeFactors.card+1 := by
  have z : a.primeFactors={a} := by
    simpa using Nat.primeFactors_prime_pow (by decide : 1≠0) pr
  have e : a ∉ b.primeFactors := fun h =>
    pr.coprime_iff_not_dvd.mp co (Nat.dvd_of_mem_primeFactors h)
  rw [rad,Nat.radical_eq_prod_primeFactors,
    Nat.primeFactors_mul pr.ne_zero (pow_ne_zero _ sq.ne_zero),
    Nat.primeFactors_pow _ (by decide : 2≠0),z,singleton_union,
    prod_insert e,Nat.prod_primeFactors_of_squarefree sq,card_insert_of_notMem e]
  exact ⟨rfl,rfl⟩

structure Normal (n : ℕ) : Prop where
  pr : (primeOf n).Prime
  rem : primeOf n%3=1
  sq : Squarefree (rootOf n)
  co : (primeOf n).Coprime (rootOf n)
  eq : rootOf n^2*primeOf n=n
  num : n.primeFactors.card=(rootOf n).primeFactors.card+1

lemma normal (hn : 0< n) (a : Allowed n) (b : Allowed (σ 1 n-1))
    (ns : ¬ IsSquare n) (cf : cubeFree n) : Normal n := by
  obtain ⟨p,e,v,pr,rem,_,co,eq,hp,eo⟩ := normal_form hn.ne' a b ns
  have le := cf p
  have one : e=1 := by obtain ⟨w,ew⟩ := eo; omega
  rw [one,pow_one] at eq
  have vp : v≠0 := by intro h; simp [h] at eq; omega
  have sq : Squarefree v := by
    apply (Nat.squarefree_iff_factorization_le_one vp).mpr
    intro q
    have dvd : v^2∣n := eq ▸ dvd_mul_left _ _
    have vq := (Nat.factorization_le_iff_dvd (pow_ne_zero _ vp) hn.ne').mpr dvd q
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at vq
    have := cf q
    omega
  obtain ⟨r,num⟩ := split_rad pr sq co
  have base : rootOf n=v := by
    rw [rootOf,eq,r]
    exact Nat.div_eq_of_eq_mul_left (mul_pos pr.pos (Nat.pos_of_ne_zero vp)) (by ring)
  have top : primeOf n=p := by
    rw [primeOf,base]
    exact Nat.div_eq_of_eq_mul_left (pow_pos (Nat.pos_of_ne_zero vp) _) eq
  constructor
  · rwa [top]
  · rw [top]
    omega
  · rwa [base]
  · rwa [top,base]
  · rw [base,top,eq,mul_comm]
  · rwa [base,eq]

#print axioms split_rad
#print axioms normal
end
end SigmaUltralog

/-! Building a chain on a block of cubefree nonsquares from the original divisibility hypotheses. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {A : Type} {v : A → ℕ} {p c u : ℕ → ℕ}
variable {k d t n r : ℕ}

open SigmaVojta.Orbit

lemma avoid_three (a : Allowed (σ 1 n-1)) (hn : 0< n) : ¬3 ∣ σ 1 n := by
  intro h
  have b := a (σ 1 n-1) 1 (mul_one _).symm (Nat.coprime_one_right _)
  have z := sigma_pos 1 _ hn.ne'
  simp only [mem_insert,mem_singleton] at b
  omega

lemma Normal.not_three (h : Normal n) (a : Allowed (σ 1 n-1)) (hn : 0< n) :
    ¬3 ∣ σ 1 (rootOf n^2) := by
  intro g
  apply avoid_three a hn
  rw [←h.eq,isMultiplicative_sigma.map_mul_of_coprime (h.co.symm.pow_left 2)]
  exact dvd_mul_of_dvd_left g _

variable {x : ℕ → ℕ}

lemma normal_chain (hn : ∀ i≤ k, 0< x i) (hh : ∀ i≤ k, Normal (x i))
    (ha : ∀ i≤ k, Allowed (σ 1 (x i)-1))
    (hc : ∀ i< k, (x i).primeFactors.card ≤ d+1)
    (st : ∀ i< k, x (i+1)+1=σ 1 (x i)) :
    Chain k d (primeOf ∘ x) (rootOf ∘ x) := by
  have zero := Nat.zero_le k
  refine ⟨?_,fun i hi => (hh i hi).sq,(hh 0 zero).pr,(hh 0 zero).rem,
    fun i hi => (hh i hi).not_three (ha i hi) (hn i hi)⟩
  refine ⟨fun i hi => (hh i hi).pr.pos,
    fun i hi => pow_pos (Nat.pos_of_ne_zero (hh i hi).sq.ne_zero) _,
    fun i hi => (hh i hi.le).pr,fun i hi => (hh i hi.le).co.symm.pow_left 2,?_,?_⟩
  · intro i hi
    rw [squared,Function.comp_apply,Nat.primeFactors_pow _ (by decide : 2≠0)]
    have r := (hh i hi.le).num
    have := hc i hi
    omega
  intro i hi
  simp only [squared,Function.comp_apply,(hh i hi.le).eq,(hh (i+1) hi).eq,st i hi]

#print axioms Normal.not_three
#print axioms normal_chain
end
end SigmaUltralog

/-! Finite lists of polynomial constraints for actual iterates satisfying the R2.H2 hypothesis. -/

namespace SigmaUltralog
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {A : Type} {v : A → ℕ} {p c u : ℕ → ℕ}
variable {k d t n r : ℕ}

open SigmaVojta.Orbit

theorem algebraic_blocks (k d : ℕ) {a : ℕ} (ap : 0< a) :
    ∃ B : Finset (Family (Parameters k d)), ∀ n : ℕ, 1< n →
      (∀ i b c : ℕ, (fun m : ℕ => σ 1 m-1)^[i] n=b*c → b.Coprime c →
        b%12 ∈ ({0,1,4,9} : Finset ℕ)) →
      ∀ j : ℕ, let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[j+i] n
      (∀ i≤ k, ¬IsSquare (x i) ∧ cubeFree (x i)) →
      (∀ i< k, (x i).primeFactors.card≤ d+1) →
      x 0^(a+1) ≤ (∏ i∈range (k+1),x i / rad (x i))^a →
      hit B (primeOf (x 0)) (catalog k d (squared (rootOf ∘ x))) := by
  obtain ⟨B,z⟩ := chain_force k d ap
  refine ⟨B,?_⟩
  intro n hn ok j x good count big
  let y := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
  have step (i : ℕ) : y (i+1)=σ 1 (y i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1< y i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step];have := sigma_ge ih;omega
  have xp (i : ℕ) : 0< x i := Nat.zero_lt_of_lt (gt (j+i))
  have b (i : ℕ) : Allowed (σ 1 (x i)-1) := by
    change Allowed (σ 1 (y (j+i))-1)
    rw [←step]
    exact ok _
  have g (i) (hi : i≤ k) : Normal (x i) :=
    normal (xp i) (ok (j+i)) (b i) (good i hi).1 (good i hi).2
  have st (i) : x (i+1)+1=σ 1 (x i) := by
    change y (j+i+1)+1=σ 1 (y (j+i))
    rw [step,Nat.sub_add_cancel (sigma_pos 1 _ (xp i).ne')]
  apply z _ _ (normal_chain (fun i _ => xp i) g (fun i _ => b i) count (fun i _ => st i))
  rw [entry,Function.comp_apply,Function.comp_apply,(g 0 (Nat.zero_le k)).eq]
  exact big

#print axioms algebraic_blocks
end
end SigmaUltralog
