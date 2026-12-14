import SigmaForkAll

/-! At each place one support penalty suffices for a pair of independent lists. -/

namespace SigmaNear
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

variable {I J A B : Type}

lemma split_price (v : Place ℚ) (a : I → ℚ) (b : J → ℚ) :
    penalty v (Sum.elim a b)≤ penalty v a+penalty v b := by
  by_cases l : ∀ i, v.abv (a i)=1
  · by_cases r : ∀ i, v.abv (b i)=1
    · have t : ∀ i, v.abv (Sum.elim a b i)=1 := by
        rintro (i|i)
        · exact l i
        · exact r i
      rw [penalty_of_unit t]
      exact add_nonneg (penalty_nonneg ..) (penalty_nonneg ..)
    rw [penalty_of_nonunit r]
    exact (penalty_le ..).trans (le_add_of_nonneg_left (penalty_nonneg ..))
  rw [penalty_of_nonunit l]
  exact (penalty_le ..).trans (le_add_of_nonneg_right (penalty_nonneg ..))

def Pays (a : A → I → ℚ) (d : A → ℚ) (w : Place ℚ → ℝ) : Prop :=
  ∀ v, ∃ k, w v≤ log (v.abv (d k))-penalty v (a k)

def splitList {T : Type} (a : A → I → T) (b : B → J → T) (p : A × B) :=
  Sum.elim (a p.1) (b p.2)

def splitDet {T : Type} [Mul T] (d : A → T) (e : B → T) (p : A × B) :=
  d p.1*e p.2

lemma split_pays {a : A → I → ℚ} {b : B → J → ℚ} {d : A → ℚ} {e : B → ℚ}
    {w z : Place ℚ → ℝ} (l : Pays a d w) (r : Pays b e z)
    (nd : ∀ i,d i≠0) (ne : ∀ i,e i≠0) :
    Pays (splitList a b) (splitDet d e) (fun v => w v+z v) := by
  intro v
  obtain ⟨i,hi⟩ := l v
  obtain ⟨j,hj⟩ := r v
  refine ⟨(i,j),?_⟩
  change _ ≤ log (v.abv (d i*e j))-penalty v (Sum.elim (a i) (b j))
  rw [map_mul,Real.log_mul (v.abv.pos (nd i)).ne' (v.abv.pos (ne j)).ne']
  linarith only [hi,hj,split_price v (a i) (b j)]

#print axioms split_price
#print axioms split_pays
end
end SigmaNear

/-! Retain the finite-place savings and allow an extra chart only at the infinite place. -/

namespace SigmaNear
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

variable {I J A B : Type}

def extra {T : Type} (F : A → T) (x : T) (o : Option A) : T := o.elim x F

lemma support_mean {d : ℕ} (w : ℕ) (dp : 0< d) :
    HasMean (benefit w d 1) (log (w:ℝ)-SigmaUltralog.cost (d:ℚ)) := by
  have m := (((hasMean_arch (P:=Place ℚ) (log (w:ℝ))).sub
    (hasMean_log (w:ℚ))).add (hasMean_log (1:ℚ))).sub
    (fee_mean (by exact_mod_cast dp.ne' : (d:ℚ)≠0))
  rw [sub_zero,add_zero] at m
  exact m

lemma support_inf (w d : ℕ) (v : NumberField.InfinitePlace ℚ) :
    benefit w d 1 (.inf v)≤0 := by
  unfold benefit
  rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl)),← Int.cast_natCast (R:=ℚ) w,
    inf_log,Int.cast_natCast,sub_self,map_one,Real.log_one,add_zero]
  exact sub_nonpos.mpr (fee_nn ..)

lemma bonus {w d z e : ℕ} {F : A → I → ℚ} {G : A → ℚ}
    (s : Pays F G (fun v => benefit w d 1 v+benefit z e 1 v))
    (f : I → ℚ) (r : ℚ) {gain : ℝ}
    (at_inf : ∀ v : NumberField.InfinitePlace ℚ, log ((Place.inf v).abv r)=gain) :
    Pays (extra F f) (extra G r)
      (fun v => benefit w d 1 v+benefit z e 1 v+arch v gain) := by
  intro v
  cases v with
  | inf v =>
    refine ⟨none,?_⟩
    have p : penalty (.inf v) f=0 := le_antisymm (penalty_le ..) (penalty_nonneg ..)
    change _ ≤ log ((Place.inf v).abv r)-penalty (.inf v) f
    dsimp only
    rw [at_inf,p,sub_zero,arch_eq (by exact (show (Place.inf v).IsInf from rfl))]
    exact add_le_of_nonpos_left (add_nonpos (support_inf w d v) (support_inf z e v))
  | fin v =>
    obtain ⟨k,h⟩ := s (.fin v)
    refine ⟨some k,?_⟩
    dsimp only
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h;cases h)),add_zero]
    exact h

#print axioms support_mean
#print axioms support_inf
#print axioms bonus
end
end SigmaNear

/-! Average the two local gains and the logarithm contributed by the additional chart. -/

namespace SigmaNear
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

variable {I J A B : Type}

lemma aggregate [Finite I] [Finite A] {w d z e : ℕ} {F : A → I → ℚ} {G : A → ℚ}
    (dp : 0< d) (ep : 0< e)
    (s : Pays F G (fun v => benefit w d 1 v+benefit z e 1 v))
    (f : I → ℚ) (r : ℚ) {gain : ℝ}
    (at_inf : ∀ v : NumberField.InfinitePlace ℚ, log ((Place.inf v).abv r)=gain)
    (nz : ∀ k i, extra F f k i ≠ 0) {L : ℝ}
    (h : ∀ sel : Place ℚ → Option A, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (extra G r (sel v))) - penalty v (extra F f (sel v))) ≤ L) :
    (log (w:ℝ)-log (rad d:ℝ))+(log (z:ℝ)-log (rad e:ℝ))+gain≤ L := by
  have pick := bonus s f r at_inf
  unfold Pays at pick
  choose sel hs using pick
  have left := ((support_mean w dp).add (support_mean z ep)).add
    (hasMean_arch (P:=Place ℚ) gain)
  have right : HasMean (fun v : Place ℚ =>
      log (v.abv (extra G r (sel v)))-penalty v (extra F f (sel v)))
      (∑ᶠ v : Place ℚ, v.weight *
        (log (v.abv (extra G r (sel v)))-penalty v (extra F f (sel v)))) :=
    ⟨(finiteSupport_log _ sel).sub (finiteSupport_penalty nz sel),rfl⟩
  have step := (left.le right hs).trans (h sel)
  linarith only [cost_rad dp,cost_rad ep,step]

#print axioms aggregate
end
end SigmaNear

/-! Inside either chain the columns are triangular with respect to the root state followed by the successive square bases. -/

namespace SigmaNear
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

variable {K : Type} [Field K] [CharZero K] {k : ℕ}
variable {X : ℕ → K} {x a : Fin k → K}

abbrev Side (k : ℕ) := Option (Fin k)

def seed {T : Type} (X : T) (x : Fin k → T) (j : Side k) := j.elim X x

def block (L : Side k → Ω[K⁄ℚ] →ₗ[K] K) (f : Side k → K) :
    Matrix (Side k) (Side k) K := Matrix.of (fun i j => L i (dlog ℚ (f j)))

lemma part (r : Path X x a) (c : Fin k → Chart) (L : Ω[K⁄ℚ] →ₗ[K] K)
    (z : L (dlog ℚ (X 0))=0) (j : Fin k)
    (before : ∀ i : Fin k, i.val< j.val → L (dlog ℚ (x i))=0) :
    L (dlog ℚ (coords (X 0) x a c (some j)))=
      factor (x j) (a j) (c j)*L (dlog ℚ (x j)) := by
  have h := r.fixed L z j before
  change L (dlog ℚ (point (x j) (a j) (c j)))=_
  rw [coord_ld,coord_ld,diff_point _ (r.pts j) h]

lemma block_det (r : Path X x a) (c : Fin k → Chart)
    (L : Side k → Ω[K⁄ℚ] →ₗ[K] K)
    (basis : ∀ i j, L i (dlog ℚ (seed (X 0) x j))=if j=i then 1 else 0) :
    (block L (coords (X 0) x a c)).det=volume x a c := by
  let o : LinearOrder (Option (Fin k)) := WithBot.linearOrder
  let : LT (Option (Fin k)) := o.toLT
  have z (i) : L (some i) (dlog ℚ (X 0))=0 := basis (some i) none
  have e (i j : Fin k) (lt : j< i) : L (some i) (dlog ℚ (x j))=0 := by
    simpa [seed,lt.ne] using basis (some i) (some j)
  have p (i j : Fin k) (l : j≤ i) :
      block L (coords (X 0) x a c) (some i) (some j)=
      factor (x j) (a j) (c j)*L (some i) (dlog ℚ (x j)) :=
    part r c _ (z i) j (fun t h => e i t (lt_of_lt_of_le (Fin.lt_def.mpr h) l))
  have up : (block L (coords (X 0) x a c)).IsUpperTriangular := by
    intro i j lt
    cases i with
    | none => exact (not_lt_bot (a:=(show WithBot (Fin k) from j)) lt).elim
    | some i =>
      cases j with
      | none => exact z i
      | some j =>
        have l : j< i := WithBot.coe_lt_coe.mp lt
        rw [p i j l.le,e i j l,mul_zero]
  rw [Matrix.det_of_isUpperTriangular up,Fintype.prod_option]
  have h : block L (coords (X 0) x a c) none none=1 := basis none none
  rw [h,one_mul]
  apply Finset.prod_congr rfl
  intro i _
  have t : L (some i) (dlog ℚ (x i))=1 := by simpa [seed] using basis (some i) (some i)
  rw [p i i le_rfl,t,mul_one]

#print axioms part
#print axioms block_det
end
end SigmaNear

/-! The off-diagonal block is zero. Thus the two finite-place Jacobians multiply. -/

namespace SigmaNear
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

variable {K : Type} [Field K] [CharZero K] {k l : ℕ}
variable {X Y : ℕ → K} {x a : Fin k → K} {y b : Fin l → K}

abbrev Ind (k l : ℕ) := Side k ⊕ Side l
abbrev Charts (k l : ℕ) := (Fin k → Chart) × (Fin l → Chart)

lemma zero_col (r : Path X x a) (c : Fin k → Chart) (L : Ω[K⁄ℚ] →ₗ[K] K)
    (zero : ∀ i, L (dlog ℚ (seed (X 0) x i))=0) (i : Side k) :
    L (dlog ℚ (coords (X 0) x a c i))=0 := by
  cases i with
  | none => exact zero none
  | some i =>
    have h : L (dlog ℚ (x i))=0 := zero (some i)
    rw [part r c L (zero none) i (fun j _ => zero (some j)),h,mul_zero]

lemma product (r : Path X x a) (s : Path Y y b)
    (B : Basis (Ind k l) K Ω[K⁄ℚ])
    (bl : ∀ i, B (Sum.inl i)=dlog ℚ (seed (X 0) x i))
    (br : ∀ i, B (Sum.inr i)=dlog ℚ (seed (Y 0) y i))
    (c : Charts k l) :
    B.det (fun j => dlog ℚ (splitList (coords (X 0) x a) (coords (Y 0) y b) c j))=
      splitDet (volume x a) (volume y b) c := by
  let M := B.toMatrix (fun j => dlog ℚ (splitList (coords (X 0) x a) (coords (Y 0) y b) c j))
  have left : M.toBlocks₁₁.det=volume x a c.1 := by
    apply block_det r c.1 (fun i => B.coord (Sum.inl i))
    intro i j
    rw [←bl]
    simp [Basis.coord_apply,Finsupp.single_apply]
  have right : M.toBlocks₂₂.det=volume y b c.2 := by
    apply block_det s c.2 (fun i => B.coord (Sum.inr i))
    intro i j
    rw [←br]
    simp [Basis.coord_apply,Finsupp.single_apply]
  have z : M.toBlocks₂₁=0 := by
    ext i j
    apply zero_col r c.1 (B.coord (Sum.inr i)) _ j
    intro t
    rw [←bl]
    simp [Basis.coord_apply]
  rw [Basis.det_apply]
  change M.det=volume x a c.1*volume y b c.2
  rw [←Matrix.fromBlocks_toBlocks M,z,Matrix.det_fromBlocks_zero₂₁,left,right]

#print axioms zero_col
#print axioms product
end
end SigmaNear

/-! Change one logarithmic coordinate into the difference of two distinct coordinates. -/

namespace SigmaNear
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

variable {I K : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]

def changed {T : Type} [Sub T] (v : I → T) (i j : I) :=
  Function.update v j (v j-v i)

def ratio {T : Type} [Field T] (v : I → T) (i j : I) := v j/(v j-v i)

lemma replacement (B : Basis I K Ω[K⁄ℚ]) (v : I → K) (hb : ∀ j, B j=dlog ℚ (v j))
    (i j : I) (ne : i≠j) (nz : ∀ t, v t≠0) :
    B.det (fun t => dlog ℚ (changed v i j t))=ratio v i j := by
  have e : (fun t => dlog ℚ (changed v i j t))=
      Function.update B j (dlog ℚ (v j-v i)) := by
    funext t
    by_cases h : t=j <;> simp [changed,h,hb]
  rw [e,det_coord]
  let L := B.coord j
  let δ := L.compDer (D ℚ K)
  have z : δ (v i)=0 := SigmaFork.kill_var L (nz i) (by
    rw [←hb];simp [L,Basis.coord_apply,ne])
  have w : L (dlog ℚ (v j))=1 := by rw [←hb];simp [L,Basis.coord_apply]
  rw [coord_ld,ld,div_eq_iff (nz j),one_mul] at w
  change L (dlog ℚ (v j-v i))=_
  rw [coord_ld,ld,map_sub,w,show L.compDer (D ℚ K) (v i)=0 from z,sub_zero]
  rfl

#print axioms replacement
end
end SigmaNear

/-! A chart family in a common model admits a uniform upper bound on its local sums. -/

namespace SigmaNear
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

variable {I A K : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {F : ℕ → A → I → ℚ} {G : ℕ → A → ℚ} {B : Basis I K Ω[K⁄ℚ]}

structure Presented (φ : K →+* U u) (B : Basis I K Ω[K⁄ℚ])
    (F : ℕ → A → I → ℚ) (G : ℕ → A → ℚ) : Prop where
  fn : ∀ i c j, F i c j≠0
  gn : ∀ i c, G i c≠0
  charts : ∃ (f : A → I → K) (g : A → K),
    (∀ c j, φ (f c j)=liftQ u (fun i => F i c j)) ∧
    (∀ c, φ (g c)=liftQ u (fun i => G i c)) ∧
    ∀ c, B.det (fun j => dlog ℚ (f c j))=g c

lemma Presented.bound [Fintype A] [Nonempty A] [Algebra.EssFiniteType ℚ K]
    (p : Presented φ B F G) (model : Model H φ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in u, ∀ sel : Place ℚ → A, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (G i (sel v))) - penalty v (F i (sel v))) ≤ charge ℚ ℚ+ε*H i := by
  obtain ⟨f,J,ef,ej,jac⟩ := p.charts
  have hf (c j) : f c j≠0 := nonzero (ef c j) (fun i => p.fn i c j)
  have hj (c) : J c≠0 := nonzero (ej c) (fun i => p.gn i c)
  have ht := fun z => mem_bddHeight.mp (model.ht z)
  have hd : ∃ l : ℕ, ∀ _ : ℕ, finrank ℚ ℚ ≤ l := ⟨_,fun _ => le_rfl⟩
  have bound := relativeJacobianBound (F:=fun _ => ℚ) (E:=fun _ => ℚ)
    (eval_quot φ) hd model.lim (cheap_Q model.lim) ht B f hf J (fun c => (jac c).symm) hj he
  have ev : ∀ᶠ i in u, ∀ c, G i c=(φ (J c)).rep i :=
    eventually_all.mpr fun c => mk_eq_iff.mp (ej c).symm
  have ew : ∀ᶠ i in u, ∀ c j, F i c j=(φ (f c j)).rep i :=
    eventually_all.mpr fun c => eventually_all.mpr fun j => mk_eq_iff.mp (ef c j).symm
  filter_upwards [ev,ew,bound] with i aj ax h
  intro sel
  simpa only [←aj,←ax] using h sel

#print axioms Presented.bound
end
end SigmaNear

/-! Add the difference chart to the two lists. Only the order of the two chosen natural coordinates is assumed. -/

namespace SigmaNear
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

variable {I A K : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {F : ℕ → A → I → ℚ} {G : ℕ → A → ℚ} {B : Basis I K Ω[K⁄ℚ]}

variable {p : ℕ → I → ℕ} {v : I → K}

def castAt (p : I → ℕ) (j : I) := (p j : ℚ)

lemma Presented.add (z : Presented φ B F G)
    (hb : ∀ j, B j=dlog ℚ (v j)) (ev : ∀ j, φ (v j)=N u (fun i => p i j))
    (pos : ∀ i j, 0< p i j) (j t : I) (ord : ∀ i, p i j < p i t) :
    Presented φ B (fun i => extra (F i) (changed (castAt (p i)) j t))
      (fun i => extra (G i) (ratio (castAt (p i)) j t)) := by
  obtain ⟨f,g,ef,eg,r⟩ := z.charts
  have ne : j≠t := by intro e;subst t;exact (lt_irrefl _ (ord 0))
  have nz (i l) : castAt (p i) l≠0 := by unfold castAt;exact_mod_cast (pos i l).ne'
  have dn (i) : castAt (p i) t-castAt (p i) j≠0 := by
    unfold castAt
    exact sub_ne_zero.mpr (by exact_mod_cast (ord i).ne')
  have nv (l) : v l≠0 := (map_ne_zero φ).mp
    ((ev l).symm ▸ N_ne u (y:=fun i => p i l) (fun i => pos i l))
  refine ⟨?_,?_,extra f (changed v j t),extra g (ratio v j t),?_,?_,?_⟩
  · rintro i (_|c) l
    · by_cases e : l=t
      · subst l
        simpa only [extra,Option.elim_none,changed,Function.update_self] using dn i
      simpa only [extra,Option.elim_none,changed,Function.update_of_ne e] using nz i l
    exact z.fn i c l
  · rintro i (_|c)
    · exact div_ne_zero (nz i t) (dn i)
    exact z.gn i c
  · rintro (_|c) l
    · by_cases e : l=t
      · subst l
        simp only [extra,Option.elim_none,changed,Function.update_self,map_sub,ev,N,castAt]
        rfl
      simp only [extra,Option.elim_none,changed,Function.update_of_ne e]
      exact ev l
    exact ef c l
  · rintro (_|c)
    · let t' : ℕ → ℚ := fun i => p i t
      let j' : ℕ → ℚ := fun i => p i j
      change φ (v t/(v t-v j))=liftQ u (t'/(t'-j'))
      simp only [map_div₀,map_sub,ev,N,t',j',liftQ,mk_div]
    exact eg c
  · rintro (_|c)
    · exact replacement B v hb j t ne nv
    exact r c

#print axioms Presented.add
end
end SigmaNear

/-! The extra term at infinity is the logarithm of the larger coordinate divided by the gap. -/

namespace SigmaNear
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

variable {I A K : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {F : ℕ → A → I → ℚ} {G : ℕ → A → ℚ} {B : Basis I K Ω[K⁄ℚ]}

def reward (u v : ℕ) := log (v:ℝ)-log ((v-u:ℕ):ℝ)
omit [Fintype I] [DecidableEq I] in
lemma real_ratio (p : I → ℕ) (j t : I) (ord : p j< p t)
    (v : NumberField.InfinitePlace ℚ) :
    log ((Place.inf v).abv (ratio (castAt p) j t))=reward (p j) (p t) := by
  have u : 0< p t := lt_of_le_of_lt (Nat.zero_le _) ord
  have n : 0< p t-p j := Nat.sub_pos_of_lt ord
  have a : (Place.inf v).abv (p t:ℚ)≠0 := ((Place.inf v).abv.pos (by positivity)).ne'
  have b : (Place.inf v).abv ((p t-p j:ℕ):ℚ)≠0 := ((Place.inf v).abv.pos (by positivity)).ne'
  unfold ratio castAt reward
  rw [←Nat.cast_sub ord.le,map_div₀,Real.log_div a b,← Int.cast_natCast (R:=ℚ) (p t),
    ←Int.cast_natCast (R:=ℚ) (p t-p j),inf_log,inf_log,Int.cast_natCast,Int.cast_natCast]

#print axioms real_ratio
end
end SigmaNear

/-! The joint bound for a model with the two finite-place gains available simultaneously. -/

namespace SigmaNear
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

variable {I A K : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {F : ℕ → A → I → ℚ} {G : ℕ → A → ℚ} {B : Basis I K Ω[K⁄ℚ]}

variable {p : ℕ → I → ℕ} {v : I → K}

lemma Presented.estimate [Fintype A] [Algebra.EssFiniteType ℚ K]
    (z : Presented φ B F G) (model : Model H φ)
    (hb : ∀ j, B j=dlog ℚ (v j)) (ev : ∀ j, φ (v j)=N u (fun i => p i j))
    (pos : ∀ i j, 0< p i j) (j t : I) (ord : ∀ i, p i j < p i t)
    {w d y e : ℕ → ℕ} (dp : ∀ i, 0< d i) (ep : ∀ i, 0< e i)
    (s : ∀ i, Pays (F i) (G i) (fun l => benefit (w i) (d i) 1 l+benefit (y i) (e i) 1 l))
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in u, (log (w i:ℝ)-log (rad (d i):ℝ))+(log (y i:ℝ)-log (rad (e i):ℝ))+
      reward (p i j) (p i t)≤ charge ℚ ℚ+ε*H i := by
  have q := z.add hb ev pos j t ord
  filter_upwards [q.bound model he] with i h
  exact aggregate (dp i) (ep i) (s i) _ _ (real_ratio (p i) j t (ord i)) (q.fn i) h

#print axioms Presented.estimate
end
end SigmaNear

/-! Use the input state and the ordered square bases for each run. Keep the products of the output bases separate. -/

namespace SigmaNear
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

variable {k l m : ℕ}

structure Record where
  x : ℕ → ℕ
  a : ℕ → ℕ

namespace Record

def root (r : Record) := state r.x r.a 0
def cost (r : Record) := chargeBase r.x r.a
def bases (k : ℕ) (r : Record) (j : Fin k) := r.x j
def factors (k : ℕ) (r : Record) (j : Fin k) := r.a j
def earned (k : ℕ) (r : Record) := ∏ j : Fin k, r.x (j.val+1)
def vec (k : ℕ) (r : Record) := seed r.root (r.bases k)
def values (k : ℕ) (r : Record) := inputs r.root (r.bases k) (r.factors k)
def scores (k : ℕ) (r : Record) := weights (r.bases k) (r.factors k)
def Valid (k m : ℕ) (r : Record) := Run k m r.x r.a

variable {r : Record} (g : r.Valid k m)
include g

lemma Valid.range (i : Side k) : 0< r.vec k i ∧ r.vec k i≤ m^5 := by
  have a : Run k m r.x r.a := g
  cases i with
  | none => exact ⟨a.first,a.init.cap⟩
  | some i => exact ⟨(a.range i).1,(a.range i).2.1⟩

lemma Valid.positive : 0< r.earned k := Finset.prod_pos fun j _ =>
  (g.row _ j.isLt).yp

lemma Valid.entries (c : Fin k → Chart) (j : Side k) : r.values k c j≠0 := by
  cases j with
  | none => exact (show (r.root:ℚ)≠0 by exact_mod_cast (g.range none).1.ne')
  | some i => exact (g.row _ i.isLt).point_ne _

lemma Valid.nonzero (c : Fin k → Chart) : r.scores k c≠0 :=
  by
    unfold scores weights volume
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact (g.row _ j.isLt).factor_ne (c j)

lemma Valid.local_gain : Pays (r.values k) (r.scores k) (benefit (r.earned k) r.cost 1) :=
  alternatives (y:=fun j : Fin k => r.x (j.val+1))
    (b:=fun j : Fin k => r.a (j.val+1)) (fun j => g.row _ j.isLt) (Run.dvd r.x r.a)

end Record

#print axioms Record.Valid.range
#print axioms Record.Valid.positive
#print axioms Record.Valid.entries
#print axioms Record.Valid.nonzero
#print axioms Record.Valid.local_gain
end
end SigmaNear

/-! Reconstruct all cofactors from the generating data on one side and evaluate its charts. -/

namespace SigmaNear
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

variable {k l : ℕ} {K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {φ : K →+* U u} {H : ℕ → ℝ}
variable {m : ℕ → ℕ} {r s : ℕ → Record}

def obs (k l : ℕ) (r s : Record) : Ind k l → ℕ := Sum.elim (r.vec k) (s.vec l)

omit [CharZero K] in
lemma realize {a : Side k → K} (g : ∀ i, (r i).Valid k (m i))
    (ev : ∀ j, φ (a j)=N u (fun i => (r i).vec k j)) :
    ∃ X x p, Path X x p ∧ (∀ j, a j=seed (X 0) x j) ∧
      (∀ c j, φ (coords (X 0) x p c j)=liftQ u (fun i => (r i).values k c j)) ∧
      (∀ c, φ (volume x p c)=liftQ u (fun i => (r i).scores k c)) := by
  let x := fun j : Fin k => a (some j)
  have ez : φ (a none)=N u (seqState (fun i => (r i).x) (fun i => (r i).a) 0) := ev none
  have ex (j : Fin k) : φ (x j)=N u (fun i => (r i).x j) := ev (some j)
  obtain ⟨X,p,e,ea,b⟩ := lift_run (s:=fun i => (r i).x) (t:=fun i => (r i).a) g ez ex
  refine ⟨X,x,p,b,?_,?_,?_⟩
  · rintro (_|j)
    · exact e.symm
    rfl
  · rw [e]
    exact transport_coords (q:=fun i => (r i).root) (s:=fun i => (r i).bases k)
      (t:=fun i => (r i).factors k) ez ex ea
  · exact transport_volume (s:=fun i => (r i).bases k) (t:=fun i => (r i).factors k) ex ea

#print axioms realize
end
end SigmaNear

/-! Realize the pair of chart families in the common basis. -/

namespace SigmaNear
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

variable {k l : ℕ} {K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {φ : K →+* U u} {H : ℕ → ℝ}
variable {m : ℕ → ℕ} {r s : ℕ → Record}

def listed (k l : ℕ) (r s : Record) := splitList (r.values k) (s.values l)
def measured (k l : ℕ) (r s : Record) := splitDet (r.scores k) (s.scores l)

lemma present {a : Ind k l → K} (g : ∀ i, (r i).Valid k (m i))
    (h : ∀ i, (s i).Valid l (m i))
    (ev : ∀ j, φ (a j)=N u (fun i => obs k l (r i) (s i) j))
    (B : Basis (Ind k l) K Ω[K⁄ℚ]) (hb : ∀ j, B j=dlog ℚ (a j)) :
    Presented φ B (fun i => listed k l (r i) (s i)) (fun i => measured k l (r i) (s i)) := by
  obtain ⟨X,x,p,pa,ax,fx,dx⟩ := realize (φ:=φ) (a:=a ∘ Sum.inl) g (fun j => ev (Sum.inl j))
  obtain ⟨Y,y,q,pb,ay,fy,dy⟩ := realize (φ:=φ) (a:=a ∘ Sum.inr) h (fun j => ev (Sum.inr j))
  refine ⟨?_,?_,splitList (coords (X 0) x p) (coords (Y 0) y q),
    splitDet (volume x p) (volume y q),?_,?_,?_⟩
  · rintro i c (j|j)
    · exact (g i).entries c.1 j
    · exact (h i).entries c.2 j
  · intro i c
    exact mul_ne_zero ((g i).nonzero c.1) ((h i).nonzero c.2)
  · rintro c (j|j)
    · exact fx c.1 j
    · exact fy c.2 j
  · intro c
    unfold measured splitDet
    rw [map_mul,dx,dy]
    rfl
  · exact product pa pb B (fun i => (hb _).trans (congrArg (dlog ℚ) (ax i)))
      (fun i => (hb _).trans (congrArg (dlog ℚ) (ay i)))

#print axioms present
end
end SigmaNear

/-! All displayed coordinates generate the field, so independence would make their differentials a basis. -/

namespace SigmaNear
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

variable {k l : ℕ} {K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {φ : K →+* U u} {H : ℕ → ℝ}
variable {m : ℕ → ℕ} {r s : ℕ → Record}

lemma full {I : Type} [Fintype I] {a : I → K}
    (gen : IntermediateField.adjoin ℚ (Set.range a)=⊤)
    (ai : AlgebraicIndependent ℚ a) :
    ∃ B : Basis I K Ω[K⁄ℚ], ∀ j, B j=dlog ℚ (a j) := by
  have l : ⊤≤ Submodule.span K (Set.range (dlog ℚ ∘ a)) := by
    rw [Set.range_comp,span_dlog_eq]
    exact (dSpan_eq_top.mpr (by rw [gen];exact top_unique (IntermediateField.le_acl _))).ge
  exact ⟨Basis.mk (li_dlog_iff.mpr ai) l,fun i => Basis.mk_apply _ _ i⟩

lemma obs_range {r s : Record} {m : ℕ} (g : r.Valid k m) (h : s.Valid l m)
    (i : Ind k l) : 0< obs k l r s i ∧ obs k l r s i≤ m^5 := by
  cases i with
  | inl j => exact g.range j
  | inr j => exact h.range j

def net (k l : ℕ) (r s : Record) (j t : Ind k l) :=
  (log (r.earned k:ℝ)-log (rad r.cost:ℝ))+(log (s.earned l:ℝ)-log (rad s.cost:ℝ))+
      reward (obs k l r s j) (obs k l r s t)

#print axioms full
#print axioms obs_range
end
end SigmaNear

/-! The gain from a close pair must be negligible relative to the scale when the generating tuple is independent. -/

namespace SigmaNear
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

variable {k l : ℕ} {K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {φ : K →+* U u} {H : ℕ → ℝ}
variable {m : ℕ → ℕ} {r s : ℕ → Record}

lemma upper [Algebra.EssFiniteType ℚ K] {a : Ind k l → K}
    (g : ∀ i, (r i).Valid k (m i)) (h : ∀ i, (s i).Valid l (m i))
    (model : Model H φ) (ev : ∀ j, φ (a j)=N u (fun i => obs k l (r i) (s i) j))
    (gen : IntermediateField.adjoin ℚ (Set.range a)=⊤)
    (ai : AlgebraicIndependent ℚ a)
    (j t : Ind k l) (ord : ∀ i, obs k l (r i) (s i) j< obs k l (r i) (s i) t)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in u, net k l (r i) (s i) j t≤ charge ℚ ℚ+ε*H i := by
  obtain ⟨B,hb⟩ := full gen ai
  have p := present g h ev B hb
  exact p.estimate (p:=fun i => obs k l (r i) (s i))
    (w:=fun i => (r i).earned k) (d:=fun i => (r i).cost)
    (y:=fun i => (s i).earned l) (e:=fun i => (s i).cost)
    model hb ev (fun i j => (obs_range (g i) (h i) j).1) j t ord
    (fun i => Run.dp (g i)) (fun i => Run.dp (h i))
    (fun i => split_pays (g i).local_gain (h i).local_gain
      (g i).nonzero (h i).nonzero) he

#print axioms upper
end
end SigmaNear

/-! A power gap in the comparison of integer products gives a positive fraction of log m. -/

namespace SigmaNear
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

variable {k l m h : ℕ} {r s : Record} {j t : Ind k l}

def Close (h m : ℕ) (r s : Record) (j t : Ind k l) :=
  let p := obs k l r s
  r.Valid k m ∧ s.Valid l m ∧ p j < p t ∧
    m*((p t-p j)*(rad r.cost*rad s.cost))^h≤
      (p t*(r.earned k*s.earned l))^h

lemma lower (g : Close h m r s j t) :
    log (m:ℝ)≤(h:ℝ)*net k l r s j t := by
  obtain ⟨a,b,e,w⟩ := g
  have mt : 0< m := Run.mp a
  have xt := (obs_range a b t).1
  have gd : 0< obs k l r s t-obs k l r s j := Nat.sub_pos_of_lt e
  have d : 0< rad r.cost := Nat.radical_pos _
  have u : 0< rad s.cost := Nat.radical_pos _
  have f := a.positive
  have p := b.positive
  have z := log_le_nat (Nat.mul_pos mt (pow_pos (Nat.mul_pos gd (Nat.mul_pos d u)) h)) w
  simp only [Nat.cast_mul,Nat.cast_pow] at z
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at z
  unfold net reward
  linarith only [z]

#print axioms lower
end
end SigmaNear

/-! In an unbounded family of close pairs independence contradicts the joint bound. -/

namespace SigmaNear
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

variable {k l h : ℕ} {j t : Ind k l}

abbrev Relation (k l : ℕ) := MvPolynomial (Ind k l) ℚ
open SigmaFork (substitute)

variable {m : ℕ → ℕ} {r s : ℕ → Record} {u : Ultrafilter ℕ}

theorem along (hp : 0< h) (tm : Tendsto m u atTop)
    (g : ∀ i, Close h (m i) (r i) (s i) j t) :
    ∃ P : Relation k l, P≠0 ∧ ∀ᶠ i in u, substitute P (obs k l (r i) (s i))=0 := by
  let H := fun i => log ((m i^5:ℕ):ℝ)
  have tp : Tendsto (fun i => m i^5) u atTop :=
    tendsto_atTop_mono (fun i => Nat.le_self_pow (by decide : 5≠0) (m i)) tm
  have hl : Tendsto H u atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tp)
  have hv (i) : H i≤ 5*log (m i:ℝ) := by
    unfold H
    rw [Nat.cast_pow,Real.log_pow]
    norm_num

  let w := fun i => obs k l (r i) (s i)
  have sz (i l) : 0< w i l ∧ w i l≤ m i^5 := obs_range (g i).1 (g i).2.1 l
  have bd (l) := bounded_input hl (X:=fun i => w i l) (fun i => (sz i l).1)
    (fun i => log_le_nat (sz i l).1 (sz i l).2)
  obtain ⟨K,f,cz,fg,φ,z,v,ez,ev,model,gen⟩ := makeModel hl (Z u w j) (Z u w) (bd j) bd
  have eq : z=v j := φ.injective (ez.trans (ev j).symm)
  rw [eq,Set.insert_eq_of_mem (Set.mem_range_self _)] at gen
  apply SigmaFork.pull_back (φ:=φ) _ ev
  intro ai
  have hr : 0<(h:ℝ) := by exact_mod_cast hp
  let ε : ℝ := 1/(20*h)
  have he : 0<ε := by unfold ε;positivity
  have bound := upper (r:=r) (s:=s) (m:=m)
    (fun i => (g i).1) (fun i => (g i).2.1) model ev gen ai j t
    (fun i => (g i).2.2.1) he
  obtain ⟨i,⟨b,c⟩,p⟩ := ((bound.and ((Tiny.const model.lim (charge ℚ ℚ)) ε he)).and
    (model.lim.eventually (eventually_gt_atTop 0))).exists
  have d := mul_le_mul_of_nonneg_left (b.trans (add_le_add_left c _)) hr.le
  have e : (h:ℝ)*(ε*H i+ε*H i)=H i/10 := by unfold ε;field_simp;ring
  rw [e] at d
  linarith [lower (g i),hv i]

#print axioms along
end
end SigmaNear

/-! Pass to a fixed rational equation, uniform in the size of the two records. -/

namespace SigmaNear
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

variable {k l h : ℕ} {j t : Ind k l}

open SigmaFork (substitute)

theorem eventually_close (u v : Ind k l) (hp : 0< h) :
    ∃ P : Relation k l, P≠0 ∧ ∃ L : ℕ, ∀ m> L, ∀ a b, Close h m a b u v →
      substitute P (obs k l a b)=0 := by
  obtain ⟨r,hr⟩ := exists_surjective_nat (Relation k l)
  let good (i : ℕ) := (Finset.range (i+1)).filter (fun j => r j≠0)
  let p (i : ℕ) := ∏ j ∈ good i, r j
  have np (i : ℕ) : p i≠0 :=
    Finset.prod_ne_zero_iff.mpr fun _ hj => (Finset.mem_filter.mp hj).2
  by_contra! fail
  choose m big a b g missed using fun i : ℕ => fail (p i) (np i) i
  let uu := Ultrafilter.of (atTop : Filter ℕ)
  have tl : Tendsto (fun i : ℕ => i) (uu : Filter ℕ) atTop := by
    change Filter.map id (uu : Filter ℕ) ≤ (atTop : Filter ℕ)
    rw [Filter.map_id]
    exact Ultrafilter.of_le _
  have tm : Tendsto m uu atTop := tendsto_atTop_mono (fun i => (big i).le) tl
  obtain ⟨P,nP,eq⟩ := along hp tm g
  obtain ⟨j,rfl⟩ := hr P
  obtain ⟨i,w,l⟩ := (eq.and (tl.eventually (eventually_ge_atTop j))).exists
  have goodj : j∈good i := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le l),nP⟩
  apply missed i
  unfold substitute p
  rw [map_prod]
  exact Finset.prod_eq_zero goodj w

def sliceAt (u : Ind k l) (n : ℕ) : Relation k l :=
  MvPolynomial.X u - MvPolynomial.C (n:ℚ)

theorem constraint (u v : Ind k l) (hp : 0< h) :
    ∃ P : Relation k l, P≠0 ∧ ∀ m a b, Close h m a b u v → substitute P (obs k l a b)=0 := by
  obtain ⟨P,np,L,hp'⟩ := eventually_close u v hp
  let R := Finset.range (L^5+1)
  have nz (n : ℕ) : sliceAt u n≠0 := by
    intro e
    have z := congrArg (MvPolynomial.eval (fun _ => (n:ℚ)+1)) e
    simp [sliceAt] at z
  refine ⟨P*∏ n ∈ R, sliceAt u n,mul_ne_zero np
    (Finset.prod_ne_zero_iff.mpr fun n _ => nz _),?_⟩
  intro m a b g
  rw [substitute,map_mul,mul_eq_zero]
  by_cases hi : L< m
  · exact Or.inl (hp' m hi a b g)
  right
  have z : obs k l a b u∈R := Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((obs_range g.1 g.2.1 u).2.trans (Nat.pow_le_pow_left (le_of_not_gt hi) _)))
  rw [map_prod]
  apply Finset.prod_eq_zero z
  simp [sliceAt]

#print axioms eventually_close
#print axioms constraint
end
end SigmaNear

/-! Substitute a constant tuple in one half of the variables. The degree bound depends only on the original relation. -/

namespace SigmaNear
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

open MvPolynomial
open SigmaFork (substitute)
variable {I : Type}

lemma width (P : MvPolynomial (I ⊕ I) ℚ) :
    ∃ D, ∀ w : I ⊕ I → MvPolynomial I ℚ, (∀ i, (w i).totalDegree≤1) →
      (aeval w P).totalDegree≤ D := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,fun w _ => ?_⟩
    rw [aeval_C]
    exact (totalDegree_C c).le
  | add p q hp hq =>
    obtain ⟨d,hd⟩ := hp
    obtain ⟨e,he⟩ := hq
    refine ⟨max d e,fun w h => ?_⟩
    rw [map_add]
    exact (totalDegree_add _ _).trans (max_le_max (hd w h) (he w h))
  | mul_X p i hp =>
    obtain ⟨d,hd⟩ := hp
    refine ⟨d+1,fun w h => ?_⟩
    rw [map_mul,aeval_X]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (hd w h) (h i))


def first (b : I → ℚ) : I ⊕ I → MvPolynomial I ℚ := Sum.elim X (C ∘ b)
def second (a : I → ℚ) : I ⊕ I → MvPolynomial I ℚ := Sum.elim (C ∘ a) X

lemma first_small (b : I → ℚ) (i) : (first b i).totalDegree≤1 := by
  cases i <;> simp [first]

lemma second_small (a : I → ℚ) (i) : (second a i).totalDegree≤1 := by
  cases i <;> simp [second]

lemma first_eval (P : MvPolynomial (I ⊕ I) ℚ) (a b : I → ℚ) :
    eval a (aeval (first b) P)=eval (Sum.elim a b) P := by
  have eq : (fun i => aeval a (first b i))=Sum.elim a b := by
    funext i
    cases i <;> simp [first]
  have e := DFunLike.congr_fun (comp_aeval (first b) (aeval a)) P
  rw [eq,AlgHom.comp_apply,aeval_eq_eval,aeval_eq_eval] at e
  exact e

lemma second_eval (P : MvPolynomial (I ⊕ I) ℚ) (a b : I → ℚ) :
    eval b (aeval (second a) P)=eval (Sum.elim a b) P := by
  have eq : (fun i => aeval b (second a i))=Sum.elim a b := by
    funext i
    cases i <;> simp [second]
  have e := DFunLike.congr_fun (comp_aeval (second a) (aeval b)) P
  rw [eq,AlgHom.comp_apply,aeval_eq_eval,aeval_eq_eval] at e
  exact e

#print axioms width
#print axioms first_small
#print axioms second_small
#print axioms first_eval
#print axioms second_eval
end
end SigmaNear

/-! If a relation holds on every ordered pair in a family, a bounded-degree nonzero equation holds on the family itself. -/

namespace SigmaNear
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

open MvPolynomial
open SigmaFork (substitute)
variable {I : Type}

lemma restriction (P : MvPolynomial (I ⊕ I) ℚ) (np : P≠0) :
    ∃ D, ∀ S : Set (I → ℚ), (∀ a∈S, ∀ b∈S, eval (Sum.elim a b) P=0) →
      ∃ Q : MvPolynomial I ℚ, Q≠0 ∧ Q.totalDegree≤ D ∧ ∀ a∈S, eval a Q=0 := by
  obtain ⟨D,w⟩ := width P
  refine ⟨D,?_⟩
  intro S pairs
  by_cases h : ∃ b∈S, aeval (first b) P≠0
  · obtain ⟨b,hb,n⟩ := h
    exact ⟨_,n,w _ (first_small b),fun a ha => (first_eval P a b).trans (pairs a ha b hb)⟩
  push Not at h
  have e : ∃ p, eval p P≠0 := by
    by_contra! bad
    apply np
    apply MvPolynomial.funext
    intro p
    rw [bad,map_zero]
  obtain ⟨p,hp⟩ := e
  let a := p ∘ Sum.inl
  let b := p ∘ Sum.inr
  refine ⟨aeval (second a) P,?_,w _ (second_small a),?_⟩
  · have f : p=Sum.elim a b := by funext i;cases i <;> rfl
    intro z
    apply hp
    rw [f,←second_eval,z,map_zero]
  intro c hc
  rw [second_eval,←first_eval,h c hc,map_zero]

#print axioms restriction
end
end SigmaNear

/-! Include equal observations by multiplying by the diagonal polynomial. Only the smaller observation needs to be listed first. -/

namespace SigmaNear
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

open MvPolynomial
open SigmaFork (substitute)
variable {k h m : ℕ}

def Tight (h m : ℕ) (r s : Record) (i : Side k) :=
  r.vec k i< s.vec k i →
    Close h m r s (Sum.inl i : Ind k k) (Sum.inr i)

lemma ordered (hp : 0< h) (i : Side k) :
    ∃ P : Relation k k, P≠0 ∧ ∀ m r s, Tight h m r s i → Tight h m s r i →
      substitute P (obs k k r s)=0 := by
  let j : Ind k k := Sum.inl i
  let t : Ind k k := Sum.inr i
  obtain ⟨P,np,ep⟩ := constraint j t hp
  obtain ⟨Q,nq,eq⟩ := constraint t j hp
  have nz : (X j-X t : Relation k k)≠0 := sub_ne_zero.mpr (MvPolynomial.X_injective
    (R:=ℚ) |>.ne (by simp [j,t]))
  refine ⟨(X j-X t)*P*Q,mul_ne_zero (mul_ne_zero nz np) nq,?_⟩
  intro m r s rs sr
  rw [substitute,map_mul,map_mul,mul_eq_zero,mul_eq_zero]
  rcases lt_trichotomy (r.vec k i) (s.vec k i) with v|v|v
  · exact Or.inl (Or.inr (ep _ _ _ (rs v)))
  · left;left
    rw [map_sub,eval_X,eval_X]
    change (r.vec k i:ℚ)-(s.vec k i:ℚ)=0
    rw [v,sub_self]
  · obtain ⟨a,b,_,d⟩ := sr v
    have e : Close h m r s t j := by
      refine ⟨b,a,v,?_⟩
      change m*((r.vec k i-s.vec k i)*(rad s.cost*rad r.cost))^h≤
        (r.vec k i*(s.earned k*r.earned k))^h at d
      rw [mul_comm (rad s.cost),mul_comm (s.earned k)] at d
      exact d
    exact Or.inr (eq _ _ _ e)

#print axioms ordered
end
end SigmaNear

/-! A whole family satisfying the pair inequalities is contained in one proper hypersurface of uniformly bounded degree. -/

namespace SigmaNear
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

open MvPolynomial
open SigmaFork (substitute)
variable {k h m : ℕ}

theorem surface (hp : 0< h) (i : Side k) :
    ∃ D, ∀ m : ℕ, ∀ R : Set Record, (∀ r∈R, ∀ s∈R, Tight h m r s i) →
      ∃ P : MvPolynomial (Side k) ℚ, P≠0 ∧ P.totalDegree≤ D ∧
        ∀ r∈R, substitute P (r.vec k)=0 := by
  obtain ⟨Q,nq,w⟩ := ordered hp i
  obtain ⟨D,d⟩ := restriction Q nq
  refine ⟨D,fun m R tight => ?_⟩
  let S := (fun r : Record => castAt (r.vec k)) '' R
  have pairs : ∀ a∈S, ∀ b∈S, eval (Sum.elim a b) Q=0 := by
    rintro _ ⟨r,hr,rfl⟩ _ ⟨s,hs,rfl⟩
    have e : Sum.elim (castAt (r.vec k)) (castAt (s.vec k))=castAt (obs k k r s) := by
      funext j
      cases j <;> rfl
    rw [e]
    exact w m r s (tight r hr s hs) (tight s hs r hr)
  obtain ⟨P,np,dp,y⟩ := d S pairs
  exact ⟨P,np,dp,fun r hr => y _ ⟨r,hr,rfl⟩⟩

#print axioms surface
end
end SigmaNear

/-! The radical of the initial state costs at most its size divided by the scale. Each output base earns at least the scale. -/

namespace SigmaNear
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

open MvPolynomial
open SigmaFork (substitute)
variable {k h m : ℕ}

lemma price (r : Record) (g : r.Valid k m) :
    rad r.cost*m^(k+1)≤ r.root*r.earned k := by
  have a : Run k m r.x r.a := g
  have le : rad r.cost≤ r.cost := Nat.le_of_dvd a.dp UniqueFactorizationMonoid.radical_dvd_self
  have one : rad r.cost*m≤ r.root := by
    calc
      _ ≤ r.cost*r.x 0 := Nat.mul_le_mul le a.init.low.le
      _ = r.root := by unfold Record.cost chargeBase Record.root state;ring
  have many : m^k≤ r.earned k := by
    calc
      _ = ∏ _ : Fin k,m := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod fun i _ => (a.range i).2.2
  rw [pow_succ',←mul_assoc]
  exact Nat.mul_le_mul one many

lemma tight_of_gap {r s : Record} (g : r.Valid k m) (u : s.Valid k m)
    (gap : m*(r.root*(s.root-r.root))^h≤(m^(k+1)*m^(k+1))^h) :
    Tight h m r s (none : Side k) := by
  intro l
  refine ⟨g,u,l,?_⟩
  change m*((s.root-r.root)*(rad r.cost*rad s.cost))^h≤
      (s.root*(r.earned k*s.earned k))^h
  let z := m^(k+1)*m^(k+1)
  have x : 0< m := Run.mp g
  have p : 0< z := by unfold z;positivity
  apply Nat.le_of_mul_le_mul_right _ (pow_pos p h)
  have step : ((s.root-r.root)*(rad r.cost*rad s.cost))*z≤
      r.root*(s.root-r.root)*(s.root*(r.earned k*s.earned k)) := by
    calc
      _ = (s.root-r.root)*((rad r.cost*m^(k+1))*(rad s.cost*m^(k+1))) := by unfold z;ring
      _ ≤ (s.root-r.root)*((r.root*r.earned k)*(s.root*s.earned k)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (price r g) (price s u))
      _ = _ := by ring
  rw [mul_assoc,←mul_pow]
  refine (Nat.mul_le_mul_left m (Nat.pow_le_pow_left step h)).trans ?_
  rw [mul_pow,←mul_assoc]
  exact (Nat.mul_le_mul_right _ gap).trans_eq (mul_comm _ _)

#print axioms price
#print axioms tight_of_gap
end
end SigmaNear

/-! A common polynomial on all records in a window with small starting values times diameter. -/

namespace SigmaNear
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

open MvPolynomial
open SigmaFork (substitute)
variable {k h m : ℕ}

theorem interval (k : ℕ) (hp : 0< h) :
    ∃ D, ∀ m T W : ℕ, m*(T*W)^h≤(m^(k+1)*m^(k+1))^h →
      ∀ R : Set Record, (∀ r∈R, r.Valid k m ∧ r.root≤ T) →
      (∀ r∈R, ∀ s∈R, s.root≤ r.root+W) →
      ∃ P : MvPolynomial (Side k) ℚ, P≠0 ∧ P.totalDegree≤ D ∧
        ∀ r∈R, substitute P (r.vec k)=0 := by
  obtain ⟨D,d⟩ := surface hp (none : Side k)
  refine ⟨D,fun m T W bound R rows diam => d m R ?_⟩
  intro r hr s hs
  have e : s.root-r.root≤ W := by have := diam r hr s hs;omega
  exact tight_of_gap (rows r hr).1 (rows s hs).1
    ((Nat.mul_le_mul_left m (Nat.pow_le_pow_left (Nat.mul_le_mul (rows r hr).2 e) h)).trans bound)

lemma gap_bound {B L : ℕ} (b : m*(4*L*B^2)^h≤ m^h) :
    m*((B*m^(k+1))*(4*L*B*m^k))^h≤(m^(k+1)*m^(k+1))^h := by
  calc
    _ = m*(4*L*B^2)^h*(m^(k+1)*m^k)^h := by rw [mul_assoc m ((4*L*B^2)^h),←mul_pow];ring
    _ ≤ m^h*(m^(k+1)*m^k)^h := Nat.mul_le_mul_right _ b
    _ = _ := by rw [←mul_pow];ring

#print axioms interval
#print axioms gap_bound
end
end SigmaNear

/-! The relative increase of a state is at most four divided by the scale. No congruences enter this argument. -/

namespace SigmaNear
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

open MvPolynomial
open SigmaFork (substitute)
variable {k h m : ℕ}

lemma step_size {x a y b B : ℕ} (g : Cell m x a y b) (pa : m≤ a)
    (cap : a*x^2≤ B*m^(k+1)) :
    a*x^2≤ b*y^2 ∧ b*y^2≤ a*x^2+4*B*m^k := by
  have p : 0< m := lt_of_lt_of_le (by decide) g.level
  have q : 1≤ x := g.xp
  have h : m*(a*x)≤ a*x^2 := by
    calc
      _ ≤ x*(a*x) := Nat.mul_le_mul_right _ g.low.le
      _ = _ := by ring
  have u : m*x^2≤ a*x^2 := Nat.mul_le_mul_right _ pa
  have v := (Nat.mul_le_mul_left m (Nat.le_mul_of_pos_right a q)).trans h
  have w := (Nat.mul_le_mul_left m (Nat.le_self_pow (by decide : 2≠0) x)).trans u
  rw [g.eq,nextVal]
  constructor
  · nlinarith
  apply Nat.le_of_mul_le_mul_left _ p
  rw [pow_succ m k] at cap
  nlinarith only [h,u,v,w,cap]

def tailAt (r : Record) (j : ℕ) : Record :=
  ⟨fun t => r.x (j+t),fun t => r.a (j+t)⟩

lemma tail_root (r : Record) (j : ℕ) : (tailAt r j).root=state r.x r.a j := rfl

lemma tail_vec (r : Record) (j : ℕ) :
    (tailAt r j).vec k=seed (state r.x r.a j) (fun i : Fin k => r.x (j+i.val)) := rfl

#print axioms step_size
#print axioms tail_root
#print axioms tail_vec
end
end SigmaNear

/-! In a string of L+k transitions, all L+1 starting records fit the same interval. -/

namespace SigmaNear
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

open MvPolynomial
open SigmaFork (substitute)
variable {k h m : ℕ}

variable {r : Record} {B L : ℕ}

structure Segment (k m B L : ℕ) (r : Record) : Prop where
  steps : r.Valid (L+k) m
  len : 0< k
  cap : ∀ i≤ L, state r.x r.a i≤ B*m^(k+1)
  high : ∀ i< L, m≤ r.a i

variable (g : Segment k m B L r)
include g

lemma Segment.valid {i : ℕ} (h : i≤ L) : (tailAt r i).Valid k m := by
  refine ⟨g.len,?_⟩
  intro j p
  have a := g.steps.row (i+j) (by omega)
  simpa only [tailAt,←Nat.add_assoc] using a

lemma Segment.range {i : ℕ} (h : i≤ L) :
    r.root≤ state r.x r.a i ∧ state r.x r.a i≤ r.root+4*i*B*m^k := by
  induction i with
  | zero => simp [Record.root]
  | succ i ih =>
    have b := ih (by omega)
    have a := step_size (g.steps.row i (by omega)) (g.high i h) (g.cap i (by omega))
    refine ⟨b.1.trans a.1, a.2.trans ?_⟩
    exact (Nat.add_le_add_right b.2 _).trans_eq (by ring)

lemma Segment.diameter {i j : ℕ} (p : i≤ L) (q : j≤ L) :
    (tailAt r j).root≤(tailAt r i).root+4*L*B*m^k := by
  rw [tail_root,tail_root]
  exact (g.range q).2.trans (Nat.add_le_add (g.range p).1
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ q))))

#print axioms Segment.valid
#print axioms Segment.range
#print axioms Segment.diameter
end
end SigmaNear

/-! For fixed k and h the degree is independent of the length L, the scale m, the cap multiplier B and all primes. -/

namespace SigmaNear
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

open MvPolynomial
open SigmaFork (substitute)
variable {k h m : ℕ}

theorem sliding (k : ℕ) (hp : 0< h) :
    ∃ D, ∀ m B L r, Segment k m B L r → m*(4*L*B^2)^h≤ m^h →
      ∃ P : MvPolynomial (Side k) ℚ, P≠0 ∧ P.totalDegree≤ D ∧
        ∀ i≤ L, substitute P (seed (state r.x r.a i) (fun j : Fin k => r.x (i+j.val)))=0 := by
  obtain ⟨D,d⟩ := interval k hp
  refine ⟨D,?_⟩
  intro m B L r g b
  let R := tailAt r '' Set.Iic L
  have rows : ∀ z∈R, z.Valid k m ∧ z.root≤ B*m^(k+1) := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨g.valid hi,g.cap i hi⟩
  have dist : ∀ y∈R, ∀ z∈R, z.root≤ y.root+4*L*B*m^k := by
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    exact g.diameter hi hj
  obtain ⟨P,n,e,t⟩ := d m _ _ (gap_bound (k:=k) b) R rows dist
  refine ⟨P,n,e,?_⟩
  intro i hi
  rw [←tail_vec]
  exact t (tailAt r i) ⟨i,hi,rfl⟩

theorem quintic :
    ∃ D, ∀ m L (r : Record), r.Valid (L+4) m → (∀ i< L, m≤ r.a i) → (4*L)^2≤ m →
      ∃ P : MvPolynomial (Side 4) ℚ, P≠0 ∧ P.totalDegree≤ D ∧
        ∀ i≤ L, substitute P (seed (state r.x r.a i) (fun j : Fin 4 => r.x (i+j.val)))=0 := by
  obtain ⟨D,d⟩ := sliding 4 (by decide : 0<2)
  refine ⟨D,?_⟩
  intro m L r rows high b
  have g : Segment 4 m 1 L r := by
    refine ⟨rows,by decide,?_,high⟩
    intro i hi
    rw [one_mul]
    exact (rows.row i (by omega)).cap
  apply d m 1 L r g
  rw [one_pow,mul_one,pow_two m]
  exact Nat.mul_le_mul_left _ b

#print axioms sliding
#print axioms quintic
end
end SigmaNear

/-! A numerical partition of the box into B subintervals. Each interval uses a single equation. -/

namespace SigmaNear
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

open MvPolynomial
open SigmaFork (substitute)
variable {k h m : ℕ}

def bucket (B T n : ℕ) := B*n/(T+1)

lemma bucket_lt {B T n : ℕ} (p : 0< B) (q : n≤ T) : bucket B T n< B := by
  rw [bucket,Nat.div_lt_iff_lt_mul (Nat.succ_pos T)]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le q) p

lemma bucket_diam {B T x y : ℕ} (e : bucket B T x=bucket B T y) :
    B*(y-x)≤ T := by
  have v := Nat.lt_mul_div_succ (B*y) (Nat.succ_pos T)
  unfold bucket at e
  rw [Nat.succ_eq_add_one,←e,mul_add,mul_one] at v
  have w := Nat.mul_div_le (B*x) (T+1)
  rw [Nat.mul_sub]
  omega

lemma bucket_close {B T : ℕ} (hp : 0< B)
    (cap : m*(T*T)^h≤(B*(m^(k+1)*m^(k+1)))^h)
    {r s : Record} (g : r.Valid k m) (d : s.Valid k m)
    (e : bucket B T r.root=bucket B T s.root) (le : r.root≤ T) :
    Tight h m r s (none : Side k) := by
  apply tight_of_gap g d
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hp h)
  rw [mul_left_comm,←mul_pow,←mul_pow,mul_left_comm B r.root]
  exact (Nat.mul_le_mul_left m (Nat.pow_le_pow_left (Nat.mul_le_mul le (bucket_diam e)) h)).trans cap

#print axioms bucket_lt
#print axioms bucket_diam
#print axioms bucket_close
end
end SigmaNear

/-! A subpower number of proper hypersurfaces suffices for every k-step record with initial value at most m^(k+1). -/

namespace SigmaNear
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

open MvPolynomial
open SigmaFork (substitute)
variable {k h m : ℕ}

theorem partition (k : ℕ) (p : 0< h) :
    ∃ D, ∀ m B T : ℕ, 0< B → m*(T*T)^h≤(B*(m^(k+1)*m^(k+1)))^h →
      ∃ P : Fin B → MvPolynomial (Side k) ℚ, (∀ i, P i≠0 ∧ (P i).totalDegree≤ D) ∧
        ∀ r : Record, r.Valid k m → r.root≤ T → ∃ i, substitute (P i) (r.vec k)=0 := by
  obtain ⟨D,d⟩ := surface p (none : Side k)
  refine ⟨D,?_⟩
  intro m B T hp cap
  let S (i : Fin B) := {r : Record | r.Valid k m ∧ r.root≤ T ∧ bucket B T r.root=i.val}
  have pair (i : Fin B) : ∀ r∈S i, ∀ s∈S i, Tight h m r s (none : Side k) := by
    intro r hr s hs
    exact bucket_close hp cap hr.1 hs.1 (hr.2.2.trans hs.2.2.symm) hr.2.1
  choose P nz de hu using fun i => d m (S i) (pair i)
  refine ⟨P,fun i => ⟨nz i,de i⟩,?_⟩
  intro r v t
  let i : Fin B := ⟨bucket B T r.root,bucket_lt hp t⟩
  exact ⟨i,hu i r ⟨v,t,rfl⟩⟩

theorem subpower (k : ℕ) (p : 0< h) :
    ∃ D, ∀ m : ℕ, 2^h≤ m →
      ∃ Q : Finset (MvPolynomial (Side k) ℚ), Q.card^h≤ m ∧
        (∀ P∈Q, P≠0 ∧ P.totalDegree≤ D) ∧
        ∀ r : Record, r.Valid k m → r.root≤ m^(k+1) → ∃ P∈Q, substitute P (r.vec k)=0 := by
  obtain ⟨D,d⟩ := partition k (show 0<2*h by omega)
  refine ⟨D,?_⟩
  intro m b
  let B := h.nthRoot m
  have a : 2≤ B := (Nat.le_nthRoot_iff p.ne').mpr b
  have r : B^h≤ m := Nat.pow_nthRoot_le (Or.inl p.ne')
  have e : B+1≤ B^2 := by nlinarith
  have w : m≤ B^(2*h) := by
    rw [pow_mul]
    exact (Nat.lt_pow_nthRoot_add_one p.ne' m).le.trans (Nat.pow_le_pow_left e _)
  have z : m*(m^(k+1)*m^(k+1))^(2*h)≤(B*(m^(k+1)*m^(k+1)))^(2*h) := by
    rw [mul_pow B]
    exact Nat.mul_le_mul_right _ w
  obtain ⟨P,u,v⟩ := d m B _ (by omega) z
  refine ⟨Finset.univ.image P,?_,?_,?_⟩
  · apply le_trans _ r
    apply Nat.pow_le_pow_left
    simpa using (Finset.card_image_le (f:=P) (s:=Finset.univ))
  · intro Q hQ
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hQ
    exact u i
  intro x y t
  obtain ⟨i,n⟩ := v x y t
  exact ⟨P i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,n⟩

#print axioms partition
#print axioms subpower
end
end SigmaNear
