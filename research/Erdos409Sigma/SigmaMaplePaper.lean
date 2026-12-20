import SigmaCedarPaper
import SigmaDoubleExpense
import SigmaLabelsClosed
import SigmaLabelsDisjoint

/-! Exact coefficient fields in chronologically selected congruence estimates. -/

/-! Earlier states may depend on a shared tuple of parameters. -/

namespace SigmaMaple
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

variable {A I J K R : Type} [Field K] [CharZero K]
variable {s : A → K} {X z : I → K} {q a : J → K} {Q B : K} {c : R → K}
variable {d : Axis A I J → Derivation ℚ K K} {π : I → R → J}
variable [LinearOrder J]

structure Early (s : A → K) (X : I → K) (q a : J → K) : Prop where
  qnz : ∀ j,q j≠0
  prior : ∀ j,a j*q j^2∈(adjoin ℚ (Set.range s ∪ Set.range X ∪ q '' Set.Iio j)).acl

lemma Early.mem (e : Early s X q a) (j : J) :
    a j ∈ Hull (join s X q) := by
  have g := axis (join s X q)
  rw [← mul_div_cancel_right₀ (a j) (pow_ne_zero 2 (e.qnz j))]
  apply div_mem _ (pow_mem (g (.inr (.inr j))) _)
  refine acl_mono (adjoin.mono ℚ _ _ ?_) (e.prior j)
  rintro _ ((⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,_,rfl⟩)
  · exact ⟨.inl i,rfl⟩
  · exact ⟨.inr (.inl i),rfl⟩
  exact ⟨.inr (.inr i),rfl⟩

lemma Early.fixed (e : Early s X q a) (h : Coordinates (join s X q) d)
    (i j : J) (l : j ≤ i) : d (.inr (.inr i)) (a j * q j^2) = 0 := by
  apply deriv_zero_of_isAlgebraic_adjoin (mem_acl.mp (e.prior j))
  rintro _ ((⟨t,rfl⟩|⟨t,rfl⟩)|⟨k,r,rfl⟩)
  · simpa only [SigmaSaving.join,Sum.elim_inr,Sum.elim_inl,reduceCtorEq,↓reduceIte]
      using h.dual (.inr (.inr i)) (.inl t)
  · simpa only [SigmaSaving.join,Sum.elim_inr,Sum.elim_inl,Sum.inr.injEq,reduceCtorEq,↓reduceIte]
      using h.dual (.inr (.inr i)) (.inr (.inl t))
  have neq : i≠k := ((show k< j from r).trans_le l).ne'
  simpa only [SigmaSaving.join,Sum.elim_inr,Sum.inr.injEq,neq,↓reduceIte]
    using h.dual (.inr (.inr i)) (.inr (.inr k))

#print axioms Early.mem
#print axioms Early.fixed
end
end SigmaMaple

/-! The row count can be chosen after the common height cost is known. -/

namespace SigmaMaple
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

variable {I A : Type} {m : ℕ}
variable [Fintype I] [Fintype A] {M Q D : ℕ} {s : A → ℕ} {X r : I → ℕ} {y : Steps I m → ℕ}

lemma total (dp : 0 < D) (mp : 0 < M) {B : ℝ}
    (a : SigmaDouble.expense s ≤ B*log (M:ℝ))
    (c : 2*(D:ℝ)*(B+1) ≤ Fintype.card I)
    (h : ∀ i,log (M:ℝ) ≤ (2*(D:ℝ))*(log (Q:ℝ)+log (r i:ℝ)-log (X i:ℝ)+
      ∑ j,log (y (atStep i j):ℝ))) :
    log (M:ℝ) ≤ balance Q s X r y := by
  have e := sum_le_sum (s:=univ) fun i _ => h i
  have v : (∑ j : Steps I m,log (y j:ℝ)) =
      ∑ i : I, ∑ j : Fin m, log (y (atStep i j):ℝ) := by
    rw [← Equiv.sum_comp (toLex : (I × Fin m) ≃ Steps I m),Fintype.sum_prod_type]
  rw [sum_const,card_univ,nsmul_eq_mul,←mul_sum,sum_add_distrib,←v] at e
  unfold SigmaDouble.expense at a
  have l := Real.log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast mp)
  have b : (0:ℝ) < 2*(D:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ b
  unfold balance
  linarith only [e,mul_le_mul_of_nonneg_left a b.le,mul_le_mul_of_nonneg_right c l]

#print axioms total
end
end SigmaMaple

/-! Pay a shared polynomial-height cost once in a triangular congruence estimate. -/

namespace SigmaMaple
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

open ArithmeticJacobian
open SigmaUltralog (Z N)
variable {A I J : Type} {u : Ultrafilter ℕ}
variable {s : ℕ → A → ℕ} {X r z : ℕ → I → ℕ} {q a y b : ℕ → J → ℕ}
variable {Q lvl : ℕ → ℕ} {H : ℕ → ℝ}
variable [Fintype A] [Fintype I] [Fintype J]
variable [LinearOrder J] {R : Type} [Fintype R]

theorem saving (f : Boxes u lvl Q s X r z q a y b)
    (l : Tendsto lvl u atTop) (sp : ∀ i,Z u s i ∈ small (rate_top l))
    (xp : ∀ n i, X n i ≤ lvl n^5)
    (v : AlgebraicIndependent ℚ (roots u s X q))
    (t : Early (Z u s) (Z u X) (Z u q) (Z u a))
    {B : U u} {c : R → U u} {π : I → R → J}
    (g : Quotients (Z u s) (N u Q) B c (Z u X) (Z u z) (Z u q) π)
    (w : ∀ᶠ n in u,rate lvl n ≤ balance (Q n) (s n) (X n) (r n) (y n)) : False := by
  have k : ∀ i,roots u s X q i ∈ small (rate_top l) := by
    rintro (i|i|j)
    · exact sp i
    · exact SigmaDouble.nat_small l (k:=5) (.of_forall fun n => xp n i)
    exact SigmaDouble.nat_small l (k:=5) (Filter.Eventually.mono f fun _ b => (b.step j).x_cap)
  obtain ⟨d,h⟩ := coordinates v
  have p := f.bound (rate_top l) k d h t.mem g.mem (g.dual h) (t.fixed h)
    (ε:=1/2) (by norm_num)
  obtain ⟨n,wn,bn,ln⟩ := (w.and (p.and ((rate_top l).eventually
    (eventually_gt_atTop (2*charge ℚ ℚ))))).exists
  linarith

#print axioms saving
end
end SigmaMaple

/-! Dependence follows when independent rows would earn more than the entire common cost. -/

namespace SigmaMaple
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

variable {u : Ultrafilter ℕ} {A I : Type} {m D : ℕ} {h : Fin m → ℕ}
variable {lvl Q B : ℕ → ℕ} {s : ℕ → A → ℕ} {q a : ℕ → I → ℕ → ℕ} {c : ℕ → Fin m → ℕ}
variable [Fintype A] [Fintype I] [LinearOrder I]

open SigmaCedar (Family record front back shares independent quot)

theorem conflict {W : ℝ} (dp : 0 < D) (l : Tendsto lvl u atTop)
    (e : ∀ n,Family h D (lvl n) (Q n) (B n) (c n) (q n) (a n))
    (sp : ∀ᶠ n in u, ∀ i,0 < s n i) (sm : ∀ i,Z u s i∈small (rate_top l))
    (price : ∀ᶠ n in u,SigmaDouble.expense (s n) ≤ W*rate lvl n)
    (g : ∀ i,Z u (data Q B c) i ∈ Hull (Z u s))
    (p : Early (Z u s) (Z u (starts q a)) (Z u (front h q)) (Z u (front h a)))
    (count : 2*(D:ℝ)*(W+1) ≤ Fintype.card I)
    (v : AlgebraicIndependent ℚ (Z u (fun n =>
      Sum.elim (fun p : I × Option (Fin m) => record h (q n p.1) (a n p.1) p.2) (s n)))) :
    False := by
  apply saving (Q:=Q) (s:=s) (X:=starts q a) (r:=first q) (z:=shares h Q B c q a)
    (q:=front h q) (a:=front h a) (y:=back h q) (b:=back h a)
    (sp.mono fun n j => (e n).box (s n) j) l sm
    (fun n i => ((e n).row i).init.cap) (independent v) p (quot e g)
  filter_upwards [price] with n cost
  exact total (m:=m) (y:=back h q n) (X:=starts q a n) (r:=first q n)
    (s:=s n) (Q:=Q n) dp ((e n).pos.trans_le (e n).le)
    cost count (e n).gain

#print axioms conflict
end
end SigmaMaple

/-! Extract finitely many exact coefficients witnessing every earlier dependence. -/

namespace SigmaMaple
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
variable {u v : Ultrafilter ℕ} {I : Type} {m D : ℕ} {h : Fin m → ℕ}
variable {lvl : ℕ → ℕ} {q a : ℕ → ℕ → ℕ}
open SigmaCedar (start obs view front base take Sample Entry witness modulus offset slope deg
  Offers Ready Row Paths bundle)
open SigmaLabels (scalars exactField)
open SigmaTables (Broad plain coords)
variable {J : Type} {c : ℕ → J} {K : ℕ} {t : ℕ → Sample m}
variable {T : Set (U u)} {A : Type} {s : ℕ → A → ℕ}
local notation "A₀" => Z u a
local notation "Y" => Z u q
local notation "X" => N u (start q a)

def Prior (F : Subfield (U u)) (h : Fin m → ℕ) (q a : ℕ → ℕ → ℕ) :=
  ∀ j,Z u a (h j)*Z u q (h j)^2∈
    (adjoin F (insert (N u (start q a)) ((Z u q ∘ h) '' Set.Iio j))).acl

def Supports (T : Set (U u)) (h : Fin m → ℕ) (q a : ℕ → ℕ → ℕ) :=
  ∀ j,Z u a (h j)*Z u q (h j)^2∈
    (adjoin ℚ (T ∪ insert (N u (start q a)) ((Z u q ∘ h) '' Set.Iio j))).acl

theorem finite_set {F : Subfield (U u)} (p : Prior F h q a) :
    ∃ T : Set (U u), T.Finite ∧ T ⊆ F ∧ Supports T h q a := by
  let G : IntermediateField ℚ (U u) := F.toIntermediateField (fun s => by
    rw [show algebraMap ℚ (U u) s=(s:U u) by simp]
    exact SubfieldClass.ratCast_mem F s)
  choose B b m₀ t using fun i => SigmaBracketBound.finite_mem
    ((SigmaBracketBound.base_iff (K:=G) (A:=insert X ((Y ∘ h) '' Set.Iio i))
      (x:=A₀ (h i)*Y (h i)^2)).mp (mem_acl.mp (p i)))
  let T := (⋃ i,B i) ∩ (F : Set (U u))
  refine ⟨T,(Set.finite_iUnion b).inter_of_left _,Set.inter_subset_right,?_⟩
  intro i
  refine acl_mono (adjoin.mono ℚ _ _ ?_) (mem_acl.mpr (t i))
  intro z hz
  rcases m₀ i hz with g|g
  · exact .inl ⟨Set.mem_iUnion_of_mem i hz,g⟩
  exact .inr g

#print axioms finite_set
end
end SigmaMaple

/-! All sample choices pull an exact coefficient to the same value. -/

namespace SigmaMaple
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
variable {u v : Ultrafilter ℕ} {I : Type} {m D : ℕ} {h : Fin m → ℕ}
variable {lvl : ℕ → ℕ} {q a : ℕ → ℕ → ℕ}
open SigmaCedar (start obs view front base take Sample Entry witness modulus offset slope deg
  Offers Ready Row Paths bundle)
open SigmaLabels (scalars exactField)
open SigmaTables (Broad plain coords)
variable {J : Type} {c : ℕ → J} {K : ℕ} {t : ℕ → Sample m}
variable {T : Set (U u)} {A : Type} {s : ℕ → A → ℕ}
local notation "A₀" => Z u a
local notation "Y" => Z u q
local notation "X" => N u (start q a)

lemma same {x : U u} (k : x∈exactField u lvl c)
    (e : Offers lvl h D K q a c t)
    (f : ∀ n,Entry (t n)) (g : Tendsto (fun n => witness (t n) (f n)) v u)
    (b : Tendsto (base t) v u) : pull g x=pull b x := by
  obtain ⟨R,o⟩ := k
  have y (j : ℕ → ℕ) (p : Tendsto j v u) : pull p x = liftQ v (x.rep ∘ j) := by
    rw [←SigmaCopies.pull_mk,mk_rep]
  rw [y _ g,y _ b]
  apply mk_eq_mk.mpr
  filter_upwards [g.eventually o,b.eventually o] with n a z
  simp only [Function.comp_apply]
  rw [a,z,(e n).1.common (f n) 0,(e n).1.label (f n) 0]

#print axioms same
end
end SigmaMaple

/-! Transfer each triangular dependence through the sampling maps with its shared parameters. -/

namespace SigmaMaple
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
variable {u v : Ultrafilter ℕ} {I : Type} {m D : ℕ} {h : Fin m → ℕ}
variable {lvl : ℕ → ℕ} {q a : ℕ → ℕ → ℕ}
open SigmaCedar (start obs view front base take Sample Entry witness modulus offset slope deg
  Offers Ready Row Paths bundle)
open SigmaLabels (scalars exactField)
open SigmaTables (Broad plain coords)
variable {J : Type} {c : ℕ → J} {K : ℕ} {t : ℕ → Sample m}
variable {T : Set (U u)} {A : Type}
local notation "A₀" => Z u a
local notation "Y" => Z u q
local notation "X" => N u (start q a)

lemma prior_rows [LinearOrder I] {s : ℕ → A → ℕ} (p : Supports T h q a)
    (f : I → ℕ → ℕ) (g : ∀ i,Tendsto (f i) v u)
    (st : ∀ i,∀ x∈T,pull (g i) x∈Hull (Z v s))
    (r : ∀ n i,Row h D (lvl n) (q (f i n)) (a (f i n))) :
    Early (Z v s) (Z v (starts (view q f) (view a f))) (Z v (front h (view q f)))
      (Z v (front h (view a f))) := by
  constructor
  · intro j
    exact N_ne v (y:=fun n => front h (view q f) n j)
      (fun n => ((r n (ofLex j).1).cell (ofLex j).2).xp)
  intro w
  obtain ⟨⟨i,j⟩,rfl⟩ := toLex.surjective w
  have z := SigmaDouble.mapped (pull (g i)) (p j)
  have ev (x : ℕ → ℕ → ℕ) : pull (g i) (Z u x (h j)) =
      Z v (front h (view x f)) (toLex (i,j)) := pull_at (g i) (fun n => x n (h j))
  rw [map_mul,map_pow,ev,ev] at z
  refine (acl_le_acl.mpr (adjoin_le_iff.mpr ?_)) z
  rintro _ ⟨x,hx,rfl⟩
  rcases hx with t|hx
  · exact acl_mono (adjoin.mono ℚ _ _ (Set.subset_union_left.trans Set.subset_union_left)) (st i x t)
  apply le_acl _
  apply subset_adjoin
  rcases hx with (rfl|⟨k,l,rfl⟩)
  · exact .inl (.inr ⟨i,(pull_at (g i) (start q a)).symm⟩)
  exact .inr ⟨atStep i k,Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,l⟩),
    (pull_at (g i) (fun n => q n (h k))).symm⟩

#print axioms prior_rows
end
end SigmaMaple

/-! Amortize the witness constants and affine selection costs over enough independent copies. -/

namespace SigmaMaple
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
variable {u v : Ultrafilter ℕ} {I : Type} {m D : ℕ} {h : Fin m → ℕ}
variable {lvl : ℕ → ℕ} {q a : ℕ → ℕ → ℕ}
open SigmaCedar (start obs view front base take Sample Entry witness modulus offset slope deg
  Offers Ready Row Paths bundle)
open SigmaLabels (scalars exactField)
open SigmaTables (Broad plain coords)
variable {J : Type} {c : ℕ → J} {K : ℕ} {t : ℕ → Sample m}
variable {T : Set (U u)} {A : Type} {s : ℕ → A → ℕ}
local notation "A₀" => Z u a
local notation "Y" => Z u q
local notation "X" => N u (start q a)

theorem exclude (e : Offers lvl h D K q a c t)
    (dp : 0< D) (l : Tendsto lvl u atTop) (p : Prior (scalars l c) h q a)
    (d : Tendsto (deg ∘ t) v atTop)
    (w : ∀ f : ∀ n,Entry (t n),Tendsto (fun n => witness (t n) (f n)) v u) : False := by
  have top : Tendsto (lvl ∘ base t) v atTop := l.comp (w (fun _ => 0))
  let y := data (modulus ∘ t) (offset ∘ t) (slope ∘ t)
  have b₁ : Tendsto (base t) v u := w (fun _ => 0)
  obtain ⟨T,ft,it,pr⟩ := finite_set p
  let Z₀ := (pull b₁ '' T) ∪ Set.range (Z v y)
  have fin : Z₀.Finite := (ft.image _).union (Set.finite_range _)
  have sm : ∀ x∈Z₀,x∈small (rate_top top) := by
    rintro _ (⟨x,a₁,rfl⟩|⟨j,rfl⟩)
    · exact SigmaDouble.along_map (l:=l) b₁ (it a₁).1
    exact SigmaDouble.nat_small top (a:=fun n => y n j) (k:=1)
      (.of_forall fun n => by rw [pow_one]; exact (e.bounds n j).2)
  obtain ⟨A,inst,s,b,m₁,p₁,g⟩ := SigmaDouble.parameters (l:=top) fin sm
  obtain ⟨W,price⟩ := SigmaDouble.expenses (l:=top) m₁ p₁
  obtain ⟨r,cost⟩ := exists_nat_ge (2*(D:ℝ)*(W+1))
  obtain ⟨f,z⟩ := SigmaDouble.copiesAt (T:=fun n => Entry (t n)) d s
    (fun n => obs h q a ∘ witness (t n)) b (fun n => (e n).1.sparse) r
  have a₀ := e.family f
  have w₀ : ∀ i,Tendsto (take t f i) v u := fun i => w (f i)
  have sc : ∀ i,∀ x∈T,pull (w₀ i) x∈Hull (Z v s) := by
    intro i x hx
    rw [same (it hx).2 e (f i) (w₀ i) b₁]
    exact g _ (.inl ⟨x,hx,rfl⟩)
  have b₀ := prior_rows pr (take t f) w₀ sc (lvl:=lvl ∘ base t) (D:=D)
    (fun n i => (a₀ n).row i)
  exact conflict (s:=s) dp top a₀ p₁ m₁ price (fun i => g _ (.inr ⟨i,rfl⟩)) b₀
    (by rwa [Fintype.card_fin]) z

#print axioms exclude
end
end SigmaMaple

/-! Allow dependence of earlier states over the exact coefficient field at polynomial height. -/

namespace SigmaMaple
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
variable {u v : Ultrafilter ℕ} {I : Type} {m D : ℕ} {h : Fin m → ℕ}
variable {lvl : ℕ → ℕ} {q a : ℕ → ℕ → ℕ}
open SigmaCedar (start obs view front base take Sample Entry witness modulus offset slope deg
  Offers Ready Row Paths bundle)
open SigmaLabels (scalars exactField)
open SigmaTables (Broad plain coords)
variable {J : Type} {c : ℕ → J} {K : ℕ} {t : ℕ → Sample m}
variable {T : Set (U u)} {A : Type} {s : ℕ → A → ℕ}
local notation "A₀" => Z u a
local notation "X" => N u (start q a)

theorem dependence (mp : 0< m) (dp : 0< D) (l : Tendsto lvl u atTop)
    (b : Broad u lvl (start q a)) (s : Small u lvl plain c)
    (e : ∀ᶠ n in u,Row h D (lvl n) (q n) (a n)) (p : Prior (scalars l c) h q a) :
    ¬ AlgebraicIndependent (exactField u lvl c) (coords u (obs h q a)) := by
  intro g
  have w := b.map (y:=obs h q a) (fun y => y none) (.of_forall fun _ => rfl)
  have j : ∀ᶠ i in u,∀ t,obs h q a i t< lvl i^6 := by
    filter_upwards [e] with i r
    have z : lvl i^5< lvl i^6 :=
      Nat.pow_lt_pow_right (by have := r.init.level;omega) (by decide)
    rintro (_|t)
    · exact r.init.cap.trans_lt z
    exact (r.cell t).x_cap.trans_lt z
  have dim : 2≤ Fintype.card (Option (Fin m)) := by simp;omega
  obtain ⟨K,bk,sk⟩ := SigmaSieveHash.affine_selection none dim 6 (2*D)
  obtain ⟨v,t,y,d,f⟩ := SigmaCedar.selectRows (Y:=Ready lvl h D q a) (K:=K) (k:=2*D)
    l (Ultrafilter.mem_coe.mp e) g w s j ⟨bk,sk⟩
  exact exclude y dp l p d f

#print axioms dependence
end
end SigmaMaple

/-! Choose a chronological differential basis over an arbitrary coefficient field. -/

namespace SigmaMaple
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
open SigmaCedar (bundle)
variable {E : Type} [Field E] [CharZero E] {x : E}

theorem chronology (K : Type) [Field K] [Algebra K E] (r : ℕ) (q : ℕ → E) (e : D K E x≠0) :
    ∃ (m : ℕ) (h : Fin m → ℕ), StrictMono h ∧ (∀ i,h i< r) ∧
      AlgebraicIndependent K (bundle x q h) ∧
      ∀ t≤ r,∀ i< t,q i ∈
        (adjoin K (insert x ((q ∘ h) '' {j | h j< t}))).acl := by
  let y := fun i : Fin r => D K E (q i.val)
  let F := SigmaRank.free E (D K E x) y
  let g := Fintype.orderIsoFinOfCardEq (↥F) rfl
  let h := fun j => (g j).val.val
  refine ⟨_,h,fun _ _ w => g.strictMono w,fun j => (g j).val.isLt,?_,?_⟩
  · apply ai_iff_li_differential.mpr
    have li := SigmaRank.picked_li E (D K E x) y e
    convert! li.comp (Equiv.optionCongr g.toEquiv) (Equiv.optionCongr g.toEquiv).injective using 1
    funext j
    cases j <;> rfl
  intro t b i w
  rw [←mem_dSpan]
  let S := insert x ((q ∘ h) '' {j | h j< t})
  have s : D K E x ∈ dSpan K S := D_mem_dSpan (Set.mem_insert _ _)
  have a : ∀ j : F,j.val.val< t → y j.val∈dSpan K S := by
    intro j l
    obtain ⟨k,rfl⟩ := g.surjective j
    exact D_mem_dSpan (Set.mem_insert_of_mem _ ⟨k,l,rfl⟩)
  apply SigmaRank.to_span E (D K E x) y _ s t a
  exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨⟨i,w.trans_le b⟩,w,rfl⟩)

#print axioms chronology
end
end SigmaMaple

/-! Algebraic closure over the new base also contains both coordinates of every earlier cell. -/

namespace SigmaMaple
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
variable {u v : Ultrafilter ℕ} {I : Type} {m D : ℕ} {h : Fin m → ℕ}
variable {lvl : ℕ → ℕ} {q a : ℕ → ℕ → ℕ}
open SigmaCedar (start obs view front base take Sample Entry witness modulus offset slope deg
  Offers Ready Row Paths bundle)
open SigmaLabels (scalars exactField)
open SigmaTables (Broad plain coords)
variable {J : Type} {c : ℕ → J} {K : ℕ} {t : ℕ → Sample m}
variable {T : Set (U u)} {A : Type} {s : ℕ → A → ℕ}
local notation "A₀" => Z u a
local notation "Y" => Z u q
local notation "X" => N u (start q a)
variable {r j : ℕ} {F : Subfield (U u)}
variable (e : Paths u lvl q a)
include e

lemma state {F : Subfield (U u)} (x : X∈F)
    (g : ∀ i< j,Y i∈F) : A₀ j*Y j^2∈F := by
  induction j with
  | zero => exact SigmaCedar.initial_eq ▸ x
  | succ j ih =>
    have t := ih (fun i w => g _ (by omega))
    have f := g j (by omega)
    have a₀ : A₀ j∈F := by
      have d := div_mem t (pow_mem f 2)
      rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ (e.prime j))] at d
    rw [eq_sub_of_add_eq (e.move j)]
    exact sub_mem (mul_mem (add_mem a₀ (one_mem _))
      (add_mem (add_mem (pow_mem f _) f) (one_mem _))) (one_mem _)

lemma prior (o : StrictMono h) (b : ∀ j,h j< r)
    (t : ∀ s≤ r,∀ i< s,Y i∈(adjoin F (insert X ((Y ∘ h) '' {j | h j< s}))).acl) :
    Prior F h q a := by
  intro j
  apply state e (F:=(adjoin F (insert X ((Y ∘ h) '' Set.Iio j))).acl.toSubfield) (le_acl _ (subset_adjoin F _ (Set.mem_insert _ _)))
  have g : {i | h i< h j}=Set.Iio j := Set.ext fun _ => o.lt_iff_lt
  have k := t (h j) (b j).le
  rw [g] at k
  exact k

lemma contains
    (t : ∀ s≤ r,∀ i< s,Y i∈(adjoin F (insert X ((Y ∘ h) '' {j | h j< s}))).acl)
    {j : ℕ} (v : j< r) : Y j ∈ (adjoin F (Set.range (bundle X Y h))).acl ∧ A₀ j ∈ (adjoin F (Set.range (bundle X Y h))).acl := by
  have w (i) (k : i< r) : Y i∈(adjoin F (Set.range (bundle X Y h))).acl := by
    refine acl_mono (adjoin.mono F _ _ ?_) (t r le_rfl i k)
    rintro _ (rfl|⟨p,_,rfl⟩)
    · exact ⟨none,rfl⟩
    exact ⟨some p,rfl⟩
  have z := state e (j:=j) (F:=(adjoin F (Set.range (bundle X Y h))).acl.toSubfield)
    (le_acl _ (subset_adjoin F _ ⟨none,rfl⟩)) (fun i l => w i (l.trans v))
  have p := div_mem z (pow_mem (w j v) 2)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (e.prime j))] at p
  exact ⟨w j v,p⟩

#print axioms state
#print axioms prior
#print axioms contains
end
end SigmaMaple

/-! A broad initial state has nonzero differential even after fixing a short label. -/

namespace SigmaMaple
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
variable {u v : Ultrafilter ℕ} {I : Type} {m D : ℕ} {h : Fin m → ℕ}
variable {lvl : ℕ → ℕ} {q a : ℕ → ℕ → ℕ}
open SigmaCedar (start obs view front base take Sample Entry witness modulus offset slope deg
  Offers Ready Row Paths bundle)
open SigmaLabels (scalars exactField)
open SigmaTables (Broad plain coords)
variable {J : Type} {c : ℕ → J} {K : ℕ} {t : ℕ → Sample m}
variable {T : Set (U u)} {A : Type} {s : ℕ → A → ℕ}
local notation "A₀" => Z u a
local notation "Y" => Z u q
local notation "X" => N u (start q a)

lemma begin_at (l : Tendsto lvl u atTop) (b : Broad u lvl (start q a)) (s : Small u lvl plain c) :
    KaehlerDifferential.D (scalars l c) (U u) X≠0 := by
  intro z
  have h := SigmaLabels.closed (l:=l) (c:=c) _ (D_eq_zero.mp z)
  have w : SigmaLabels.Known u lvl c (fun i => (start q a i : ℚ)) :=
    SigmaLabels.of_mk.mp h.2
  obtain ⟨B,p,t⟩ := SigmaLabels.small_label s w 2
  have y := b.map (y:=fun i => (start q a i:ℚ)) (fun y => y.num.toNat)
    (.of_forall fun i => by simp only [Rat.num_natCast,Int.toNat_natCast])
  obtain ⟨n,hn,e⟩ := (t.and (y 1 (fun n => B n ())
    (p.mono fun n d => by simpa only [pow_one] using d ()))).exists
  exact e hn

#print axioms begin_at
end
end SigmaMaple

/-! Truncating the selected indices preserves independence and all earlier state dependencies. -/

namespace SigmaMaple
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
variable {u v : Ultrafilter ℕ} {I : Type} {m D : ℕ} {h : Fin m → ℕ}
variable {lvl : ℕ → ℕ} {q a : ℕ → ℕ → ℕ}
open SigmaCedar (start obs view front base take Sample Entry witness modulus offset slope deg
  Offers Ready Row Paths bundle)
open SigmaLabels (scalars exactField)
open SigmaTables (Broad plain coords)
variable {J : Type} {c : ℕ → J} {K : ℕ} {t : ℕ → Sample m}
variable {T : Set (U u)} {A : Type} {s : ℕ → A → ℕ}
local notation "A₀" => Z u a
local notation "Y" => Z u q
local notation "X" => N u (start q a)

theorem truncate_selection {r : ℕ} (b : r≤ m) {F : Subfield (U u)}
    (p : Prior F h q a) (g : AlgebraicIndependent F (bundle X Y h)) :
    ∃ t : Fin r → ℕ,(∀ i,t i=h (Fin.castLE b i)) ∧
      Prior F t q a ∧ AlgebraicIndependent F (coords u (obs t q a)) := by
  let f := Fin.castLE b
  refine ⟨h ∘ f,fun _ => rfl,?_,?_⟩
  · intro j
    refine acl_mono (adjoin.mono F _ _ ?_) (p (f j))
    rintro _ (rfl|⟨k,l,rfl⟩)
    · exact Set.mem_insert _ _
    have t : k.val< j.val := l
    exact Set.mem_insert_of_mem _ ⟨⟨k.val,t.trans j.isLt⟩,t,rfl⟩
  have fi : Function.Injective f := fun _ _ d => Fin.ext (congrArg (Fin.val (n:=m)) d)
  convert! g.comp (Option.map f) (Option.map_injective fi) using 1
  funext j
  cases j <;> rfl

#print axioms truncate_selection
end
end SigmaMaple

/-! Algebraic membership increases when the coefficient subfield increases. -/

namespace SigmaMaple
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

lemma enlarge {E : Type} [Field E] [CharZero E] {F G : Subfield E}
    (e : F ≤ G) {T : Set E} {x : E} (h : x∈(adjoin F T).acl) :
    x∈(adjoin G T).acl := by
  let k (L : Subfield E) : IntermediateField ℚ E := L.toIntermediateField (fun s => by
    rw [show algebraMap ℚ E s=(s:E) by simp]
    exact SubfieldClass.ratCast_mem L s)
  apply mem_acl.mpr
  apply (SigmaBracketBound.base_iff (K:=k G) (A:=T)).mpr
  have w := (SigmaBracketBound.base_iff (K:=k F) (A:=T) (x:=x)).mp (mem_acl.mp h)
  exact mem_acl.mp (acl_mono (adjoin.mono ℚ _ _ (Set.union_subset_union e Set.Subset.rfl))
    (mem_acl.mpr w))

#print axioms enlarge
end
end SigmaMaple

/-! The chronological basis has fewer inputs than any uniformly profitable selection length. -/

namespace SigmaMaple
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
variable {u v : Ultrafilter ℕ} {I : Type} {m D : ℕ} {h : Fin m → ℕ}
variable {lvl : ℕ → ℕ} {q a : ℕ → ℕ → ℕ}
open SigmaCedar (start obs view front base take Sample Entry witness modulus offset slope deg
  Offers Ready Row Paths bundle)
open SigmaLabels (scalars exactField)
open SigmaTables (Broad plain coords)
variable {J : Type} {c : ℕ → J} {K : ℕ} {t : ℕ → Sample m}
variable {T : Set (U u)} {A : Type} {s : ℕ → A → ℕ}
local notation "A₀" => Z u a
local notation "Y" => Z u q
local notation "X" => N u (start q a)
variable {r j : ℕ} {F : Subfield (U u)}
variable (e : Paths u lvl q a)
include e

theorem short (b : Broad u lvl (start q a)) (s : Small u lvl plain c)
    (mp : 0< m) (dp : 0< D)
    (room : ∀ h : Fin m → ℕ, StrictMono h → (∀ j,h j< r) →
      ∀ᶠ n in u,Row h D (lvl n) (q n) (a n)) :
    ∃ (k : ℕ) (g : Fin k → ℕ),k< m ∧
      ∀ i< r, Y i∈(adjoin (scalars e.top c) (Set.range (bundle X Y g))).acl ∧
        A₀ i∈(adjoin (scalars e.top c) (Set.range (bundle X Y g))).acl := by
  obtain ⟨k,g,o,t,d,f⟩ := chronology (scalars e.top c) r Y (begin_at e.top b s)
  refine ⟨k,g,?_,fun _ v => contains e f v⟩
  by_contra! bad
  obtain ⟨h,eq,p,w⟩ := truncate_selection bad (prior e o t f) d
  have oh : StrictMono h := by
    intro i j z
    rw [eq,eq]
    exact o z
  have a₁ := room h oh (fun i => eq i ▸ t _)
  refine dependence mp dp e.top b s a₁ p (SigmaLabels.arbitrary w ?_)
  intro i
  refine SigmaDouble.nat_small e.top (a:=fun n => obs h q a n i) (k:=5) ?_
  filter_upwards [a₁] with n row
  cases i with
  | none => exact row.init.cap
  | some j => exact (row.cell j).x_cap

#print axioms short
end
end SigmaMaple

/-! Uniform profit from every increasing selection bounds the rank of the whole observed interval. -/

namespace SigmaMaple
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
variable {u v : Ultrafilter ℕ} {I : Type} {m D : ℕ} {h : Fin m → ℕ}
variable {lvl : ℕ → ℕ} {q a : ℕ → ℕ → ℕ}
open SigmaCedar (start obs view front base take Sample Entry witness modulus offset slope deg
  Offers Ready Row Paths bundle)
open SigmaLabels (scalars exactField)
open SigmaTables (Broad plain coords)
variable {J : Type} {c : ℕ → J} {K : ℕ} {t : ℕ → Sample m}
variable {T : Set (U u)} {A : Type} {s : ℕ → A → ℕ}
local notation "A₀" => Z u a
local notation "Y" => Z u q
local notation "X" => N u (start q a)
variable {r j : ℕ} {F : Subfield (U u)}
variable (e : Paths u lvl q a)
include e

theorem rank (b : Broad u lvl (start q a)) (s : Small u lvl plain c)
    (mp : 0< m) (dp : 0< D)
    (room : ∀ h : Fin m → ℕ, StrictMono h → (∀ j,h j< r) →
      ∀ᶠ n in u,Row h D (lvl n) (q n) (a n))
    (z : Fin (m+1) → U u)
    (w : ∀ j,z j ∈ (adjoin (exactField u lvl c) ((Y '' Set.Iio r) ∪ (A₀ '' Set.Iio r))).acl) :
    ¬ AlgebraicIndependent (exactField u lvl c) z := by
  intro v
  obtain ⟨k,g,t,j⟩ := short e b s mp dp room
  let G := exactField u lvl c
  have inc : scalars e.top c ≤ G := inf_le_right
  have a₁ : (adjoin G ((Y '' Set.Iio r) ∪ (A₀ '' Set.Iio r))).acl ≤
      (adjoin G (Set.range (bundle X Y g))).acl := by
    apply acl_le_acl.mpr
    apply adjoin_le_iff.mpr
    rintro _ (⟨i,y,rfl⟩|⟨i,y,rfl⟩)
    · exact enlarge inc (j i y).1
    exact enlarge inc (j i y).2
  have p := (SigmaCedar.compare (p:=bundle X Y g) v (fun i => a₁ (w i))).1
  rw [Fintype.card_fin,Fintype.card_option,Fintype.card_fin] at p
  omega

#print axioms rank
end
end SigmaMaple
