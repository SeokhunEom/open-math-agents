import SigmaCedarPaper

/-! Use a smaller modulus when the support has any fixed positive power size. -/

/-! For a tuple outside subpower lists choose a smaller scale at which all exceptional sets are avoided. -/

namespace SigmaElm
noncomputable section
open Filter Finset Module MvPolynomial
open scoped Classical
open SigmaPaint (Sparse point)
open SigmaTables (Broad plain points coords)
open SigmaLabels (exactField Known)
open SigmaFlatCover (threshold limit cut Uncovered)
open SigmaLookup (Small)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J H : Type} [Fintype H] {k m d L K : ℕ} {c : ℕ → J} {f : ℕ → H → ℕ}
open SigmaCedar (Space test trim avoid Sample Entry deg witness Uniform modulus offset slope)
variable {d₀ : ℕ}

def size (k n : ℕ) := Nat.nthRoot (k+1) n

def Escapes (u : Ultrafilter ℕ) (N : ℕ → ℕ) (c : ℕ → J) (k : ℕ) (f : ℕ → I) :=
  ∀ W : ℕ → J → Finset I,(∀ᶠ n in atTop,∀ j,(W n j).card≤ size k n) →
    ∀ᶠ i in u,f i∉W (N i) (c i)

lemma escapes {f : ℕ → I} (w : ¬Small u N c f) : ∃ k,Escapes u N c k f := by
  unfold SigmaLookup.Small at w
  push Not at w
  obtain ⟨k,t⟩ := w
  refine ⟨k,fun W g => ?_⟩
  apply t W
  filter_upwards [g,eventually_ge_atTop 1] with n b hn
  intro j
  have r := (Nat.le_nthRoot_iff (Nat.succ_ne_zero k)).mp (b j)
  by_cases h : (W n j).card=0
  · rw [h]
    exact (Nat.pow_le_pow_left (by decide : 0≤1) _).trans (by simpa using hn)
  exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (Nat.le_succ _)).trans r

lemma growth (k : ℕ) : Tendsto (size k) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  filter_upwards [eventually_ge_atTop (B^(k+1))] with n h
  exact (Nat.le_nthRoot_iff (Nat.succ_ne_zero k)).mpr h

lemma height {n : ℕ} (h : 1< size k n) : n ≤ size k n ^ (2*(k+1)) := by
  have y : ¬ (size k n+1)^(k+1)≤ n :=
    mt (Nat.le_nthRoot_iff (Nat.succ_ne_zero k)).mpr (Nat.not_succ_le_self _)
  rw [pow_mul]
  exact (lt_of_not_ge y).le.trans (Nat.pow_le_pow_left (by nlinarith) _)

lemma upper (k n : ℕ) : size k n≤ n :=
  (Nat.le_self_pow (Nat.succ_ne_zero k) _).trans
    (Nat.pow_nthRoot_le (.inl (Nat.succ_ne_zero k)))

#print axioms escapes
#print axioms growth
#print axioms height
#print axioms upper
end
end SigmaElm

/-! Scale the size threshold independently of the prescribed table coefficients. -/

namespace SigmaElm
noncomputable section
open Filter Finset Module MvPolynomial
open scoped Classical
open SigmaPaint (Sparse point)
open SigmaTables (Broad plain points coords)
open SigmaLabels (exactField Known)
open SigmaFlatCover (threshold limit cut Uncovered)
open SigmaLookup (Small)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J H : Type} [Fintype H] {k m d L K : ℕ} {c : ℕ → J} {f : ℕ → H → ℕ}
open SigmaCedar (Space test trim avoid Sample Entry deg witness Uniform modulus offset slope)
variable {d₀ : ℕ}

lemma sparse_fiber (l : Tendsto N u atTop) (g : AlgebraicIndependent (exactField u N c) (coords u f))
    (a : Escapes u N c k f) (b : ∀ᶠ i in u,∀ j,f i j< N i^m)
    {X : Set ℕ} (w : X∈u) (K d L B : ℕ) :
    ∃ n ≥ B,∃ j,∃ T ⊆ points f N {i | i∈X ∧ c i=j} m n,
      size k n^K ≤ T.card^(K+1) ∧ Sparse (fun t : ↥T => t.val) d L := by
  by_contra! h
  choose! W r z t using fun n j (p : B≤ n) =>
    trim (points f N {i | i∈X ∧ c i=j} m n) (n:=size k n) (h n p j)
  let R := fun n j => Uncovered (test d) (points f N {i | i∈X ∧ c i=j} m n) (W n j)
  have y := avoid g W ((l.eventually (eventually_ge_atTop B)).mono fun i e => r _ _ e)
  have x := a R (by
    filter_upwards [eventually_ge_atTop B,(growth k).eventually (eventually_ge_atTop 1),(growth k).eventually (SigmaFlatCover.allowance K
      ((2*(L+1))^finrank ℚ (Space H d)))] with n hn one rn
    intro j
    have d₀ := (Nat.pow_le_pow_left (t n j hn).le (2*K+1+1)).trans rn.le
    by_contra! g₀
    exact (not_lt_of_ge d₀) ((Nat.pow_le_pow_right one (Nat.le_succ _)).trans_lt
      (Nat.pow_lt_pow_left g₀ (by omega))))
  obtain ⟨i,hi,hb,hx,hy,hB⟩ :=
    ((show ∀ᶠ i in u, i∈X from Ultrafilter.mem_coe.mpr w).and
      (b.and (x.and (y.and (l.eventually (eventually_ge_atTop B)))))).exists
  apply hx
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => mem_range.mpr (hb j),
    i,⟨hi,rfl⟩,rfl,rfl⟩,fun p hp => hy p hp (fun e => z _ _ hB (e ▸ hp))⟩

lemma packet (l : Tendsto N u atTop) (g : AlgebraicIndependent (exactField u N c) (coords u f))
    (a : Escapes u N c k f) (b : ∀ᶠ i in u,∀ j,f i j< N i^m)
    {X : Set ℕ} (w : X∈u) (K d L B : ℕ) :
    ∃ n ≥ B,∃ (j : J) (R : Type) (_ : Fintype R) (v : R → ℕ),
      (∀ t,(v t∈X ∧ c (v t)=j) ∧ N (v t)=n) ∧ Function.Injective (f ∘ v) ∧
      size k n^K ≤ (Fintype.card R)^(K+1) ∧ Sparse (f ∘ v) d L := by
  obtain ⟨n,k,j,T,p,vv,h⟩ := sparse_fiber l g a b w K d L B
  choose v x y z using fun i : T => (mem_filter.mp (p i.property)).2
  have e : f ∘ v=Subtype.val := funext z
  refine ⟨n,k,j,T,inferInstance,v,fun t => ⟨x t,y t⟩,?_⟩
  rw [e,Fintype.card_coe]
  exact ⟨Subtype.val_injective,vv,h⟩

#print axioms sparse_fiber
#print axioms packet
end
end SigmaElm

/-! Use a smaller congruence modulus on a family of any fixed positive power size. -/

namespace SigmaElm
noncomputable section
open Filter Finset Module MvPolynomial
open scoped Classical
open SigmaPaint (Sparse point)
open SigmaTables (Broad plain points coords)
open SigmaLabels (exactField Known)
open SigmaFlatCover (threshold limit cut Uncovered)
open SigmaLookup (Small)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J H : Type} [Fintype H] {k m d L K : ℕ} {c : ℕ → J} {f : ℕ → H → ℕ}
open SigmaCedar (Space test trim avoid Sample Entry deg witness Uniform modulus offset slope)
variable {d₀ : ℕ}
open SigmaDouble (Band relabel)
variable {a : ℕ → Option (Fin m) → ℕ}

def Rule (m : ℕ) (k K : ℕ) :=
  0 < K ∧ ∀ d c : ℕ,0< c → ∃ D L,∀ᶠ n : ℕ in atTop,
    ∀ {I : Type} [Fintype I] (f : I → Option (Fin m) → ℕ),
    Function.Injective f → (∀ i j,f i j ≤ n^(2*(k+1)*6)) →
    n^K ≤ (Fintype.card I)^(K+1) → SigmaPaint.Sparse f D L →
    SigmaSieveHash.Hashed f none n 2 K d c

set_option maxHeartbeats 800000 in
lemma samples (l : Tendsto N u atTop) (g : AlgebraicIndependent (exactField u N c) (coords u (a)))
    (a' : Escapes u N c k a)
    (b : ∀ᶠ i in u,∀ j,a i j< N i^6) (h : Rule m k K)
    {X : Set ℕ} (w : X∈u) (d : ℕ) :
    ∃ t,Uniform (size k ∘ N) a N 2 K t ∧ d=deg t ∧ ∀ i,witness t i∈X := by
  obtain ⟨D,L,p⟩ := h.2 d 2 (by decide)
  obtain ⟨B,bh⟩ := eventually_atTop.1 ((growth k).eventually (p.and (eventually_gt_atTop 1)))
  obtain ⟨n,y,j,I,ii,f,z,v,r,t⟩ := packet l g a' b
    (show X ∩ {i | ∀ j,a i j< N i^6}∈u from inter_mem w (Ultrafilter.mem_coe.mp b))
    K D L B
  have bn (i : I) (j : Option (Fin m)) : (a ∘ f) i j ≤ size k n^(2*(k+1)*6) := by
    rw [pow_mul]
    have h₀ := Nat.pow_le_pow_left (height (bh n y).2) 6
    apply le_trans _ h₀
    rw [← (z i).2]
    exact ((z i).1.1.2 j).le
  obtain ⟨M,R,rr,e,mp,_,ml,mu,mf,_,len,sp,o,C,ob,ct,cs,hc⟩ := (bh n y).1 (a ∘ f) v bn r t
  have pos : 0< Fintype.card R := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,zero_pow (by omega : K+2≠0)] at len
    exact (not_lt.mpr len) (Nat.zero_lt_one.trans (bh n y).2)
  obtain ⟨m,em⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let E : Fin (m+1) ≃ R := (Fintype.equivFinOfCardEq em).symm
  let F := fun i => f (e (E i))
  have level (i) : N (F i)=n := (z (e (E i))).2
  refine ⟨(d,M,o,(fun j => C (some j)),⟨m,F⟩),⟨fun i j => congrArg (size k) ((level i).trans (level j).symm),
    fun i j => (level i).trans (level j).symm,?_,ob,(fun j => cs (some j)),?_,relabel E ((a ∘ f) ∘ e) sp⟩,
    rfl,fun i => (z (e (E i))).1.1.1⟩
  · intro i
    change Band (size k (N (F i))) 2 K M
    rw [level]
    exact ⟨mp,ml,mu,mf⟩
  intro i
  have w' := hc (E i)
  rw [Fintype.sum_option,ct,one_mul,←add_assoc] at w'
  exact w'

#print axioms samples
end
end SigmaElm

/-! The congruence rows preserve the original level and project to the prescribed sample. -/

namespace SigmaElm
noncomputable section
open Filter Finset Module MvPolynomial
open scoped Classical
open SigmaPaint (Sparse point)
open SigmaTables (Broad plain points coords)
open SigmaLabels (exactField Known)
open SigmaFlatCover (threshold limit cut Uncovered)
open SigmaLookup (Small)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J H : Type} [Fintype H] {k m d L K : ℕ} {c : ℕ → J} {f : ℕ → H → ℕ}
open SigmaCedar (Space test trim avoid Sample Entry deg witness Uniform modulus offset slope)
variable {d₀ : ℕ}
open SigmaDouble (Band relabel)
variable {a : ℕ → Option (Fin m) → ℕ}

theorem selectRows (l : Tendsto N u atTop) {Y : Set ℕ} (hy : Y∈u)
    (g : AlgebraicIndependent (exactField u N c) (coords u (a)))
    (a' : Escapes u N c k a)
    (b : ∀ᶠ i in u,∀ j,a i j< N i^6) (h : Rule m k K) :
    ∃ (v : Ultrafilter ℕ) (t : ℕ → Sample m),(∀ i,Uniform (size k ∘ N) a N 2 K (t i) ∧ ∀ j,witness (t i) j∈Y) ∧
      Tendsto (fun i => deg (t i)) v atTop ∧
      ∀ f : ∀ i,Entry (t i),Tendsto (fun i => witness (t i) (f i)) v u := by
  let T := {t : Sample m // Uniform (size k ∘ N) a N 2 K t ∧ ∀ j,witness t j∈Y}
  obtain ⟨t₀,u₀,_,y₀⟩ := samples l g a' b h hy 0
  let : Nonempty T := ⟨⟨t₀,u₀,y₀⟩⟩
  obtain ⟨r,e⟩ := exists_surjective_nat T
  let t := fun i => (r i).val
  have : (SigmaCedar.refineRows u t).NeBot := by
    rw [Filter.neBot_iff,ne_eq,←Filter.empty_mem_iff_bot]
    rintro ⟨X,hx,D,m⟩
    obtain ⟨z,p,q,w⟩ := samples l g a' b h (X:=X ∩ Y) (inter_mem hx hy) D
    obtain ⟨i,hi⟩ := e ⟨z,p,fun i => (w i).2⟩
    have q' : t i=z := congrArg Subtype.val hi
    apply m i
    · rw [q']
      exact q.le
    rw [q']
    exact fun i => (w i).1
  refine ⟨Ultrafilter.of (SigmaCedar.refineRows u t),t,fun i => (r i).property,?_,?_⟩
  · apply tendsto_atTop.2
    intro D
    exact Ultrafilter.of_le _ (show {i | D ≤ deg (t i)}∈SigmaCedar.refineRows u t from
      ⟨Set.univ,Filter.univ_mem,D,fun _ v _ => v⟩)
  intro f X hx
  exact Ultrafilter.of_le _ (show {i | witness (t i) (f i)∈X}∈SigmaCedar.refineRows u t from
    ⟨X,Ultrafilter.mem_coe.mp hx,0,fun i _ v => v (f i)⟩)

#print axioms selectRows
end
end SigmaElm

/-! At quintic height any fixed positive logarithmic gain from the modulus suffices. -/

namespace SigmaElm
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
open SigmaSaving
open SigmaUltralog (N Z)
variable {u v : Ultrafilter ℕ} {I : Type} {k K : ℕ} {h : Fin 4 → ℕ}
variable {lvl : ℕ → ℕ} {q a : ℕ → ℕ → ℕ}
open SigmaCedar (obs Prior start Ready Paths Row Sample Entry deg Uniform base take witness
  view modulus offset slope Family prior_rows conflict)
open SigmaDouble (Band)
open SigmaTables (plain coords)
open SigmaLabels (exactField)
variable {J : Type} {c : ℕ → J} {t : ℕ → Sample 4}

variable {M Q : ℕ} {x y : ℕ → ℕ}

abbrev factor (k : ℕ) := 3*(k+1)

lemma increase (p : Band (size k M) 2 K Q) : M≤ Q^factor k := by
  have b := height (p.pos.trans_le p.upper)
  rw [pow_mul] at b
  rw [factor,pow_mul]
  exact b.trans (Nat.pow_le_pow_left p.lower _)

lemma promote (r : Row h 1 M x y) (k : ℕ) : Row h (factor k) M x y := by
  have mp := (show 1≤ M by have := r.init.level;omega)
  refine ⟨r.init,r.cell,?_⟩
  have b : initial x y ≤ x 0*∏ j,x (h j+1) := by
    have d := r.margin
    rw [pow_one,pow_one,mul_comm (initial _ _),mul_assoc] at d
    exact Nat.le_of_mul_le_mul_left d mp
  rw [mul_comm (initial x y ^ _),mul_assoc M (x 0),mul_pow M _ (factor k)]
  exact Nat.mul_le_mul (Nat.le_self_pow (by unfold factor;omega : factor k≠0) M) (Nat.pow_le_pow_left b _)

lemma gain (r : Row h 1 M x y) (p : Band (size k M) 2 K Q) :
    log (M:ℝ) ≤ (2*(factor k:ℝ))*(log (Q:ℝ)+log (x 0:ℝ)-log (initial x y:ℝ)+
      ∑ j, log (x (h j+1):ℝ)) := by
  have mp : 0< M := by have := r.init.level;omega
  have xp := r.init.xp
  have ip := r.pos
  have qp := Nat.zero_lt_one.trans p.pos
  have b : initial x y ≤ x 0*∏ j,x (h j+1) := by
    have d := r.margin
    rw [pow_one,pow_one,mul_comm (initial _ _),mul_assoc] at d
    exact Nat.le_of_mul_le_mul_left d mp
  have t := Real.log_le_log (show (0:ℝ) < initial x y by positivity)
    (show (initial x y:ℝ) ≤ (x 0:ℝ)*∏ j,(x (h j+1):ℝ) by exact_mod_cast b)
  have z (j) : (x (h j+1):ℝ)≠0 := Nat.cast_ne_zero.mpr (r.cell j).yp.ne'
  rw [Real.log_mul (by positivity) (prod_ne_zero_iff.mpr (fun j _ => z j)),
    Real.log_prod (fun j _ => z j)] at t
  have l := Real.log_le_log (show (0:ℝ)< M by positivity)
    (show (M:ℝ)≤(Q:ℝ)^factor k by exact_mod_cast increase p)
  rw [Real.log_pow] at l
  have a := mul_le_mul_of_nonneg_left t (show (0:ℝ) ≤ factor k by positivity)
  linarith [Real.log_nonneg (show (1:ℝ)≤ M by exact_mod_cast mp)]

#print axioms increase
#print axioms promote
#print axioms gain
end
end SigmaElm

/-! The smaller modulus suffices after selecting more independent rows. -/

namespace SigmaElm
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
open SigmaSaving
open SigmaUltralog (N Z)
variable {u v : Ultrafilter ℕ} {I : Type} {k K : ℕ} {h : Fin 4 → ℕ}
variable {lvl : ℕ → ℕ} {q a : ℕ → ℕ → ℕ}
open SigmaCedar (obs Prior start Ready Paths Row Sample Entry deg Uniform base take witness
  view modulus offset slope Family prior_rows conflict)
open SigmaDouble (Band)
open SigmaTables (plain coords)
open SigmaLabels (exactField)
variable {J : Type} {c : ℕ → J} {t : ℕ → Sample 4}

def Offers (lvl : ℕ → ℕ) (h : Fin 4 → ℕ) (k K : ℕ) (q a : ℕ → ℕ → ℕ)
    (t : ℕ → Sample 4) :=
  ∀ n,Uniform (size k ∘ lvl) (obs h q a) lvl 2 K (t n) ∧
    ∀ j,witness (t n) j∈Ready lvl h 1 q a

theorem Offers.family (e : Offers lvl h k K q a t) (f : I → ∀ n,Entry (t n)) (n) :
    Family h (factor k) ((lvl ∘ base t) n) (modulus (t n)) (offset (t n)) (slope (t n))
      (view q (take t f) n) (view a (take t f) n) := by
  have b := (e n).1
  have p := b.band 0
  refine ⟨Nat.zero_lt_one.trans p.pos,p.upper.trans (upper k _),?_,b.off,b.small,?_,fun i => b.div _⟩
  · intro i
    have w : Row h 1 (lvl (witness (t n) 0)) (q (take t f i n)) (a (take t f i n)) := by
      rw [←b.label (f i n) 0]
      exact (e n).2 _
    exact gain w p
  intro i
  change Row h (factor k) (lvl (witness (t n) 0)) _ _
  rw [←b.label (f i n) 0]
  exact promote ((e n).2 _) k

theorem Offers.bounds (e : Offers lvl h k K q a t) (n) (i : Params 4) :
    0< data (modulus ∘ t) (offset ∘ t) (slope ∘ t) n i ∧
    data (modulus ∘ t) (offset ∘ t) (slope ∘ t) n i≤(lvl ∘ base t) n :=
  (e.family (fun (_ : Unit) _ => 0) n).bounds i


theorem Offers.contra (e : Offers lvl h k K q a t)
    (l : Tendsto lvl u atTop) (p : Prior u h q a)
    (d : Tendsto (deg ∘ t) v atTop)
    (w : ∀ f : ∀ n,Entry (t n),Tendsto (fun n => witness (t n) (f n)) v u) : False := by
  have top : Tendsto (lvl ∘ base t) v atTop := l.comp (w (fun _ => 0))
  let y := data (modulus ∘ t) (offset ∘ t) (slope ∘ t)
  obtain ⟨S,b,g⟩ := SigmaPick.subset (Z v y)
  let s : ℕ → S → ℕ := fun n i => y n i
  let r := 2*factor k*(Fintype.card S+1)
  obtain ⟨f,z⟩ := SigmaDouble.copiesAt (T:=fun n => Entry (t n)) d s
    (fun n => obs h q a ∘ witness (t n)) b (fun n => (e n).1.sparse) r
  have a₀ := e.family f
  have w₀ : ∀ i,Tendsto (take t f i) v u := fun i => w (f i)
  have b₀ := prior_rows p (take t f) w₀ (lvl:=lvl ∘ base t) (D:=factor k) (fun n i => (a₀ n).row i)
  exact conflict (s:=s) (by unfold factor;omega) top a₀ (fun n i => e.bounds n i) g b₀
    (by rw [Fintype.card_fin]) z

#print axioms Offers.family
#print axioms Offers.bounds
#print axioms Offers.contra
end
end SigmaElm

/-! No power-saving breadth assumption is needed beyond escaping subpower lists. -/

namespace SigmaElm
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
open SigmaSaving
open SigmaUltralog (N Z)
variable {u v : Ultrafilter ℕ} {I : Type} {k K : ℕ} {h : Fin 4 → ℕ}
variable {lvl : ℕ → ℕ} {q a : ℕ → ℕ → ℕ}
open SigmaCedar (obs Prior start Ready Paths Row Sample Entry deg Uniform base take witness
  view modulus offset slope Family prior_rows conflict)
open SigmaDouble (Band)
open SigmaTables (plain coords)
open SigmaLabels (exactField)
variable {J : Type} {c : ℕ → J} {t : ℕ → Sample 4}

theorem dependence (l : Tendsto lvl u atTop)
    (b : ¬Small u lvl c (start q a))
    (e : ∀ᶠ n in u,Row h 1 (lvl n) (q n) (a n)) (p : Prior u h q a) :
    ¬ AlgebraicIndependent (exactField u lvl c) (coords u (obs h q a)) := by
  intro g
  have z : ¬Small u lvl c (obs h q a) :=
    fun w => b (w.map (fun y => y none))
  obtain ⟨k,w⟩ := escapes z
  have j : ∀ᶠ i in u,∀ t,obs h q a i t< lvl i^6 := by
    filter_upwards [e] with i r
    have z : lvl i^5< lvl i^6 :=
      Nat.pow_lt_pow_right (by have := r.init.level;omega) (by decide)
    rintro (_|t)
    · exact r.init.cap.trans_lt z
    exact (r.cell t).x_cap.trans_lt z
  have dim : 2≤ Fintype.card (Option (Fin 4)) := by simp
  obtain ⟨K,bk,sk⟩ := SigmaSieveHash.affine_selection none dim (2*(k+1)*6) 2
  obtain ⟨v,t,y,d,f⟩ := selectRows (Y:=Ready lvl h 1 q a) (K:=K) (k:=k)
    l (Ultrafilter.mem_coe.mp e) g w j ⟨bk,sk⟩
  exact Offers.contra y l p d f

#print axioms dependence
end
end SigmaElm

/-! If the starting state escapes subpower lists, five observations are dependent even over exact labels. -/

namespace SigmaElm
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
open SigmaSaving
open SigmaUltralog (N Z)
variable {u v : Ultrafilter ℕ} {I : Type} {k K : ℕ} {h : Fin 4 → ℕ}
variable {lvl : ℕ → ℕ} {q a : ℕ → ℕ → ℕ}
open SigmaCedar (obs Prior start Ready Paths Row Sample Entry deg Uniform base take witness
  view modulus offset slope Family prior_rows conflict)
open SigmaDouble (Band)
open SigmaTables (plain coords)
open SigmaLabels (exactField)
variable {J : Type} {c : ℕ → J} {t : ℕ → Sample 4}
open SigmaCedar (bundle chronology enlarge)
local notation "A" => Z u a
local notation "Y" => Z u q
local notation "X" => N u (start q a)
variable (e : Paths u lvl q a)
include e

theorem five (b : ¬Small u lvl c (start q a))
    (r : ℕ) (z : Fin 5 → U u)
    (w : ∀ j,z j ∈ (adjoin (exactField u lvl c) ((Y '' Set.Iio r) ∪ (A '' Set.Iio r))).acl) :
    ¬ AlgebraicIndependent (exactField u lvl c) z := by
  intro g
  obtain ⟨m,h,o,t,d,f⟩ := chronology r Y e.initial
  let F := exactField u lvl c
  let T := Set.range (bundle X Y h)
  have k : (adjoin F ((Y '' Set.Iio r) ∪ (A '' Set.Iio r))).acl ≤ (adjoin F T).acl := by
    apply acl_le_acl.mpr
    apply adjoin_le_iff.mpr
    rintro _ (⟨i,v,rfl⟩|⟨i,v,rfl⟩)
    · exact enlarge F (e.contains f v).1
    exact enlarge F (e.contains f v).2
  obtain ⟨p,l⟩ := SigmaCedar.compare (p:=bundle X Y h) g (fun j => k (w j))
  rw [Fintype.card_fin,Fintype.card_option,Fintype.card_fin] at p
  have a₀ := e.upper t d
  have eq : m=4 := by omega
  subst m
  have u₀ : bundle X Y h=coords u (obs h q a) := by
    funext j
    cases j <;> rfl
  have ai := l (by simp)
  rw [u₀] at ai
  exact dependence e.top b (e.rows h) (e.prior o t f) ai

#print axioms five
end
end SigmaElm
