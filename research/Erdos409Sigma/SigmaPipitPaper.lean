import SigmaNightjarPaper
import SigmaBlocksAll

/-! Uniform bounds on integral paths in affine alphabets and a nonperiodic obstruction to a squarefree-free orbit. -/

/-! A finite alphabet of expanding rational affine maps with a common cross-coprimality condition. -/

namespace SigmaPipit
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaNightjar
open scoped Classical
open SigmaLookup (rate rate_top)
variable {u : Ultrafilter ℕ} {B J m : ℕ} {I : Type}

structure Data (I : Type) where
  scale : ℕ
  D : I → ℕ
  A : I → ℕ
  Y : I → ℕ
  j : ℕ → I
  X : ℕ → ℕ

structure Run (F : Data I) (B J m : ℕ) : Prop where
  start : 0 < F.X 0 ∧ F.X 0 ≤ F.scale^J
  den : ∀ i,0 < F.D i ∧ F.D i ≤ F.scale^J ∧ rad (F.D i) ≤ B
  num : ∀ i,0 < F.A i ∧ F.A i ≤ F.scale^J ∧ rad (F.A i) ≤ B
  bias : ∀ i,F.Y i ≤ F.scale^J
  growth : ∀ i,F.scale ≤ F.D i ∧ F.scale*F.D i^J ≤ F.A i^J
  clean : ∀ i k,(F.D i).Coprime (F.A k)
  row : ∀ n < m,F.D (F.j n)*F.X (n+1) = F.A (F.j n)*F.X n + F.Y (F.j n)

variable {F : ℕ → Data I}

def col (u : Ultrafilter ℕ) (g : ℕ → I → ℕ) (i : I) := N u (fun n => g n i)

lemma letters [Finite I] (u : Ultrafilter ℕ) (F : ℕ → Data I) :
    ∃ j : ℕ → I,∀ k,∀ᶠ n in u,(F n).j k=j k := by
  refine Classical.axiomOfChoice (β:=fun _ : ℕ => I)
    (r:=fun k i => ∀ᶠ n in u,(F n).j k=i) ?_
  intro k
  have g : ∀ᶠ n in u,∃ i ∈ (Set.univ : Set I),(F n).j k=i :=
    .of_forall fun _ => ⟨_,Set.mem_univ _,rfl⟩
  obtain ⟨i,_,w⟩ := (Ultrafilter.eventually_exists_mem_iff Set.finite_univ).mp g
  exact ⟨i,w⟩

lemma row (g : ∀ n, Run (F n) B J n) (t : (u:Filter ℕ) ≤ atTop)
    {j : ℕ → I} (h : ∀ k,∀ᶠ n in u,(F n).j k=j k) (k : ℕ) :
    col u (fun n => (F n).D) (j k)*col u (fun n => (F n).X) (k+1)=
    col u (fun n => (F n).A) (j k)*col u (fun n => (F n).X) k+
      col u (fun n => (F n).Y) (j k) := by
  unfold col N
  rw [←map_mul,←map_mul,←map_add]
  apply mk_eq_mk.mpr
  filter_upwards [h k,(eventually_gt_atTop k).filter_mono t] with n r s
  have e := (g n).row k s
  rw [r] at e
  simp only [Pi.mul_apply,Pi.add_apply]
  exact_mod_cast e

#print axioms letters
#print axioms row
end
end SigmaPipit

/-! Uniformly bound the length of arbitrary integral paths in a finite expanding alphabet. -/

namespace SigmaPipit
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith SigmaUltralog SigmaVojta SigmaNightjar
open scoped Classical
open SigmaLookup (rate rate_top)
variable {u : Ultrafilter ℕ} {B J m : ℕ} {I : Type}

lemma obstruction [Finite I] {F : ℕ → Data I} (g : ∀ n,Run (F n) B J n)
    (t : (u:Filter ℕ) ≤ atTop) (l : Tendsto (fun n => (F n).scale) u atTop) : False := by
  let D := col u (fun n => (F n).D)
  let A := col u (fun n => (F n).A)
  let Y := col u (fun n => (F n).Y)
  let X := col u (fun n => (F n).X)
  obtain ⟨j,h⟩ := letters u F
  have d : ∀ i,Block l (D i) :=
    fun i => block (B:=B) (J:=J) l (.of_forall fun n => (g n).den i)
  have a : ∀ i,Block l (A i) :=
    fun i => block (B:=B) (J:=J) l (.of_forall fun n => (g n).num i)
  have big : Big (X 0) := by
    filter_upwards [rep_nat u (fun n => (F n).X 0)] with n e
    rw [show (X 0).rep n=((F n).X 0:ℚ) from e]
    exact_mod_cast (g n).start.1
  refine chain (X:=X) (Y:=Y) (j:=j) d a ?_ ?_ ?_ big (fun _ => Pos.nat _)
    (fun _ => Pos.nat _) (fun _ => Pos.nat _) (row g t h) ?_ ?_
  · exact fun i => SigmaDouble.nat_small (k:=J) l (.of_forall fun n => (g n).bias i)
  · exact SigmaDouble.nat_small (k:=J) l (.of_forall fun n => (g n).start.2)
  · exact fun _ => SigmaDenominators.nat_mem l _
  · exact fun i => expand (J:=J) l (d i) (a i)
      (.of_forall fun n => ⟨((g n).den i).1,((g n).growth i).2⟩)
  intro i
  obtain ⟨p,e⟩ := SigmaNightjar.select (B:=B) l (d i).1
    (.of_forall fun n => ⟨((g n).growth i).1,((g n).den i).2.2⟩)
  exact ⟨p,e,fun k => SigmaNightjar.coprime l (d i).1 (a k).1 e
    (.of_forall fun n => ⟨((g n).den i).1,((g n).num k).1,(g n).clean i k⟩)⟩

theorem uniform (I : Type) [Finite I] (B J : ℕ) :
    ∃ m : ℕ,∀ F : Data I,m ≤ F.scale → ¬Run F B J m := by
  by_contra! h
  choose F w g using h
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have k : (u:Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  apply obstruction g k
  exact tendsto_atTop.2 fun b => ((eventually_ge_atTop b).filter_mono k).mono
    fun n e => e.trans (w n)

#print axioms obstruction
#print axioms uniform
end
end SigmaPipit

/-! Each cofactor at most B contributes at least a factor of two after raising the slope to power B. -/

namespace SigmaPipit
noncomputable section
open Finset SigmaExtension SigmaBlocks SigmaPipit
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {B L J m n k i r d a : ℕ} {I : Type}
variable {c x f : ℕ → ℕ} {b : I → ℕ} {j : ℕ → I}

lemma binomial (x n : ℕ) : (x+n)*x^n ≤ x*(x+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,←mul_assoc x ((x+1)^n)]
    exact le_trans (by nlinarith [Nat.zero_le (n*x^n)]) (Nat.mul_le_mul_right (x+1) ih)

lemma twice (p : 1 < a) (e : a ≤ J) : 2*a^J ≤ σ 1 a^J := by
  apply le_trans _ (Nat.pow_le_pow_left (sigma_ge p) _)
  apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_of_lt p)
  rw [←mul_assoc]
  exact (Nat.mul_le_mul_right _ (show a*2 ≤ a+J by omega)).trans (binomial a J)

lemma stretch (g : Large c) (h : Bounded c B) (s : B ≤ J) (i k : ℕ) :
    2^k ≤ bottom c i k ∧ 2^k*bottom c i k^J ≤ topCoeff c i k^J := by
  induction k with
  | zero => simp [bottom,topCoeff]
  | succ k ih =>
    have u := g (i+k)
    rw [bottom,topCoeff,mul_pow,mul_pow,pow_succ]
    refine ⟨Nat.mul_le_mul ih.1 u,?_⟩
    rw [mul_mul_mul_comm]
    exact Nat.mul_le_mul ih.2 (twice u ((h _).2.trans s))

lemma upper_bound (h : Bounded c B) (s : B*L*4 ≤ J) (i : ℕ) (e : k ≤ L*n) :
    bottom c i k^4 ≤ (2^n)^J := by
  have p : B ≤ 2^B := (Nat.lt_two_pow_self).le
  have y := (bounded_product h i k).trans (Nat.pow_le_pow_left p _)
  apply (Nat.pow_le_pow_left y 4).trans
  rw [←pow_mul,←pow_mul,←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [← mul_assoc B k 4]
  calc
    _ ≤ B*(L*n)*4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e)
    _ = n*(B*L*4) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ s

lemma cop (h : Clean c) (i j k r : ℕ) :
    (bottom c i k).Coprime (topCoeff c j r) := by
  induction k with
  | zero => exact Nat.coprime_one_left _
  | succ k ih => exact ih.mul_left (h.top _ _ _)

#print axioms binomial
#print axioms twice
#print axioms stretch
#print axioms upper_bound
#print axioms cop
end
end SigmaPipit

/-! Describe a concatenation by representative factors inside the same cofactor string. -/

namespace SigmaPipit
noncomputable section
open Finset SigmaExtension SigmaBlocks SigmaPipit
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {B L J m n k i r d a : ℕ} {I : Type}
variable {c x f : ℕ → ℕ} {b : I → ℕ} {j : ℕ → I}
variable {len : I → ℕ} {k₀ : ℕ}

structure Words (c f : ℕ → ℕ) (b len : I → ℕ) (j : ℕ → I) (n L m : ℕ) : Prop where
  start : f 0=0
  lengths : ∀ i,n ≤ len i ∧ len i ≤ L*n
  inside : ∀ i,b i+len i ≤ f m
  step : ∀ i < m,f i+len (j i)=f (i+1)
  same : ∀ i < m,SigmaPeriod.Agree c c (f i) (b (j i)) (len (j i))

lemma Words.last (w : Words c f b len j n L m) (h : i ≤ m) : f i ≤ f m := by
  induction h using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ _ h ih =>
    rw [←w.step _ h] at ih
    exact (Nat.le_add_right ..).trans ih

lemma Words.transport (w : Words c f b len j n L m) {q : ℕ → ℕ}
    (e : ∀ i < f m,c i=q i) : Words q f b len j n L m := by
  refine ⟨w.start,w.lengths,w.inside,w.step,?_⟩
  intro i hi t ht
  have u := w.last hi
  rw [←w.step _ hi] at u
  have v := w.inside (j i)
  rw [← e _ (show f i+t < f m by omega),← e _ (show b (j i)+t < f m by omega)]
  exact w.same i hi t ht

lemma Words.apply (w : Words c f b len j n L m) (h : Rows x c (f m)) (e : i < m) :
    bottom c (b (j i)) (len (j i))*x (f (i+1)) =
    topCoeff c (b (j i)) (len (j i))*x (f i)+bias c (b (j i)) (len (j i)) := by
  have d := w.last e
  rw [←w.step _ e] at d
  obtain ⟨u,v,y⟩ := SigmaPeriod.equal_prefix (w.same i e)
  rw [←u,←v,←y,←w.step _ e]
  exact composed (y:=x) _ _ (fun k hk => h _ (by omega))

#print axioms Words.last
#print axioms Words.transport
#print axioms Words.apply
end
end SigmaPipit

/-! Build an affine path from any parsing into factors whose lengths lie in one fixed range. -/

namespace SigmaPipit
noncomputable section
open Finset SigmaExtension SigmaBlocks SigmaPipit
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {B L J m n k i r d a : ℕ} {I : Type}
variable {c x f : ℕ → ℕ} {b : I → ℕ} {j : ℕ → I}
variable {len : I → ℕ} {k₀ : ℕ}

def power (B L J : ℕ) := B+B*L*4+J

def path (x c f : ℕ → ℕ) (b len : I → ℕ) (j : ℕ → I) (n : ℕ) : Data I where
  scale := 2^n
  D i := bottom c (b i) (len i)
  A i := topCoeff c (b i) (len i)
  Y i := bias c (b i) (len i)
  j := j
  X k := x (f k)

lemma Words.run (w : Words c f b len j n L m) (p : Large c) (q : Bounded c B)
    (h : Clean c) (r : Rows x c (f m)) (o : 0 < x 0)
    (k : x 0 ≤ (2^n)^J) :
    Run (path x c f b len j n) (B^2).factorial (power B L J) m := by
  have t : B*L*4 ≤ power B L J := by unfold power;omega
  have u : B ≤ power B L J := by unfold power;omega
  have v (i) := upper_bound q t (b i) (w.lengths i).2
  have a (i) := integrals p (b i) (len i)
  have s (i) : bottom c (b i) (len i) ≤ (2^n)^power B L J :=
    (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans (v i)
  refine ⟨?_,?_,?_,?_,?_,fun _ _ => cop h _ _ _ _,fun i hi => w.apply r hi⟩
  · simp only [path,w.start]
    exact ⟨o,k.trans (Nat.pow_le_pow_right (by positivity) (by unfold power;omega))⟩
  · intro i
    exact ⟨(a i).1,s i,SigmaBlocks.support (i:=b i) (n:=len i) q (Or.inl rfl)⟩
  · intro i
    exact ⟨(a i).1.trans_le (a i).2.1,
      (a i).2.2.1.trans ((Nat.pow_le_pow_right (a i).1 (by decide : 2 ≤ 4)).trans (v i)),
      SigmaBlocks.support (i:=b i) (n:=len i) q (Or.inr rfl)⟩
  · exact fun i => (a i).2.2.2.trans (v i)
  · intro i
    have y := stretch p q u (b i) (len i)
    have l := Nat.pow_le_pow_right (show 0 < 2 by decide) (w.lengths i).1
    exact ⟨l.trans y.1,(Nat.mul_le_mul_right _ l).trans y.2⟩

#print axioms Words.run
end
end SigmaPipit

/-! A counterexample cannot repeatedly parse long simple stretches using a fixed number of distinct long factors. -/

namespace SigmaPipit
noncomputable section
open Finset SigmaExtension SigmaBlocks SigmaPipit
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {B L J m n k i r d a : ℕ} {I : Type}
variable {c x f : ℕ → ℕ} {b : I → ℕ} {j : ℕ → I}
variable {len : I → ℕ} {k₀ : ℕ}

lemma shorten {F : Data I} (h : Run F B J m) (e : k ≤ m) : Run F B J k :=
  ⟨h.start,h.den,h.num,h.bias,h.growth,h.clean,fun _ v => h.row _ (v.trans_le e)⟩

theorem window_bound (I : Type) [Finite I] (B L J : ℕ) :
    ∃ M : ℕ,∀ {x : ℕ → ℕ} {a m n : ℕ} {f : ℕ → ℕ} {b len : I → ℕ} {j : ℕ → I},
      Orbit x → Window x a (f m) B → Words (SigmaBlocks.letters x a) f b len j n L m →
      x a ≤ (2^n)^J → n < M ∨ m < M := by
  obtain ⟨K,h⟩ := uniform I (B^2).factorial (power B L J)
  refine ⟨K+1,?_⟩
  intro x a m n f b len j o v w small
  by_contra! e
  have t : 0 < f m := by
    have i := w.lengths (j 0)
    have u := w.inside (j 0)
    omega
  obtain ⟨c,p,q,g,l,z⟩ := SigmaBlocks.window o v t
  have s : 0 < x (a+0) := Nat.zero_lt_of_lt (o.pos _)
  have k : x (a+0) ≤ (2^n)^J := by simpa using small
  have r := (w.transport l).run p q g (simple_rows p z) s k
  exact h _ (le_trans (Nat.le_of_succ_le e.1) (Nat.lt_two_pow_self.le))
    (shorten r (Nat.le_of_succ_le e.2))

theorem direct (z : ℕ) (hz : 1 < z)
    (ok : ∀ i a b : ℕ,(fun m : ℕ => σ 1 m-1)^[i] z=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) :
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] z
    (∃ i,Squarefree (x i)) ∨
      ∀ d B L J : ℕ,∃ M : ℕ,∀ (a m n : ℕ) (f : ℕ → ℕ) (b len : Fin d → ℕ) (j : ℕ → Fin d),
        Window x a (f m) B → Words (SigmaBlocks.letters x a) f b len j n L m →
        x a ≤ (2^n)^J → n < M ∨ m < M := by
  intro x
  by_cases done : ∃ i,Squarefree (x i)
  · exact Or.inl done
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1 < x i := by
    induction i with
    | zero => exact hz
    | succ i ih => rw [step];have := sigma_ge ih;omega
  have o : Orbit x := ⟨gt,fun i pr => done ⟨i,pr.squarefree⟩,ok,step⟩
  refine Or.inr fun d B L J => ?_
  obtain ⟨M,h⟩ := window_bound (Fin d) B L J
  exact ⟨M,fun _ _ _ _ _ _ _ => h o⟩

#print axioms shorten
#print axioms window_bound
#print axioms direct
end
end SigmaPipit
