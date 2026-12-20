import SigmaHelmPaper

/-! A uniform length bound for finite memory affine rules with bounded ambiguity in bases or ratios. -/

/-! Finite ambiguity in either the trial base or its ratio to the actual base is enough for any fixed number of past pairs. -/

namespace SigmaLatch
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R)
open SigmaTone (seq hull)
open SigmaChord (Chain Returns Slot view source)
open SigmaPipe (row coeff Hit Below Tested Slice Follows Cubic Echo cubic slice sampled value)
open SigmaHelm (Tests identify tests)
open SigmaMast (Light light ready whole)
variable {u v : Ultrafilter ℕ} {a q h τ N : ℕ → ℕ} {i j k m r d L : ℕ}
local notation "A" => seq v (view τ a)
local notation "Q" => seq v (view τ q)
variable {Z Y : Fin j → Slot r → R v}
variable {S : Set (R v)} {D : Fin k → ℕ → ℕ}
variable {z : ℕ → Fin j}
variable {U T : Fin j → ℕ → Slot r → ℚ}

def Candidates (Z Y : Fin j → Slot r → R v) (F G : ℕ → R v) (S : Set (R v)) :=
  ∀ i (t : Fin j),F (i+r)*G (i+r)^2=row (Z t) F G i*row (Y t) F G i^2 →
    G (i+r)/row (Y t) F G i∈S ∨ row (Y t) F G i∈S

lemma extra (c : Chain v N τ a q d) (s : Tests v N D S) {y : R v}
    (p : Q i/y∈S ∨ y∈S) : Tests v N D {Q i/y} := by
  refine ⟨s.1,?_⟩
  rintro _ rfl t
  rcases p with h|h
  · exact s.2 _ h t
  have e (P : ℕ → ℕ) (g : Below v N P) :
      SigmaReed.gauge P (Q i/y)=1 ↔ SigmaReed.gauge P y=1 := by
    have a := (SigmaPipe.at_place c g (g.mono fun _ p => p.1) i).2
    let w := SigmaReed.place v (g.mono fun _ p => p.1)
    change w.v (Q i/y)=1 ↔ w.v y=1
    change w.v (Q i)=1 at a
    rw [w.div,a,one_div,inv_eq_one]
  exact fun P g => (e _ g).mpr (s.2 _ h (fun j => (e _ (s.1 j)).mp (t j)) P g)

theorem follow (c : Chain v N τ a q d) (s : Tests v N D S)
    (p : Candidates Z Y A Q S) {f g : ℕ → R v} (e : Cubic f g)
    (l : Follows (Z ∘ z) (Y ∘ z) f g) (b : ∀ i≤ r,f i=A (i+m) ∧ g i=Q (i+m))
    (t : ∀ i,Tested D (f i) (g i)) (u : Light N 1 f) (y : Light N 1 g)
    (a₀ : ∀ i,|f i|< seq v (SigmaChord.X τ a q) (i+m)) :
    ∀ i,f i=A (i+m) ∧ g i=Q (i+m) := by
  have R₀ : Cubic A Q := SigmaTone.link c.step
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases t₀ : i≤ r
    · exact b i t₀
    obtain ⟨j,f₀⟩ := Nat.exists_eq_add_of_le (le_of_not_ge t₀)
    rw [add_comm r j] at f₀
    subst i
    have v := SigmaPipe.product (m:=m) R₀ e (show 0< j+r by omega) ih
    apply identify c (extra c s ?_) (t _) (Set.mem_singleton _) v (u.near _) (y.near _) (a₀ _)
    have h := (l j).1.trans (SigmaPipe.row_shift j m _ ih)
    have w := (l j).2.trans (SigmaPipe.row_shift j m _ ih)
    rw [h,w,add_right_comm j r m] at v
    rw [w,add_right_comm j r m]
    exact p _ (z j) v.symm

#print axioms extra
#print axioms follow
end
end SigmaLatch

/-! Uniform denominator tests on an arbitrarily long echo force finite shift rank. -/

namespace SigmaLatch
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R)
open SigmaTone (seq hull)
open SigmaChord (Chain Returns Slot view source)
open SigmaPipe (row coeff Hit Below Tested Slice Follows Cubic Echo cubic slice sampled value)
open SigmaHelm (Tests identify tests)
open SigmaMast (Light light ready whole)
variable {u v : Ultrafilter ℕ} {a q h τ N : ℕ → ℕ} {i j k m r d L : ℕ}
local notation "A" => seq v (view τ a)
local notation "Q" => seq v (view τ q)
variable {Z Y : Fin j → Slot r → R v}
variable {S : Set (R v)} {D : Fin k → ℕ → ℕ}
variable {z : ℕ → Fin j}
variable {U T : Fin j → ℕ → Slot r → ℚ}

theorem realize {V : Submodule (R v) (ℕ → R v)} [FiniteDimensional (R v) V]
    {f g : ℕ → ℕ → R v}
    (s : Slice u h (coeff v ∘ U ∘ z) (coeff v ∘ T ∘ z) A Q V f g)
    (c : Chain v N τ a q d) (t : Tests v N D S)
    (p : Candidates (coeff v ∘ U) (coeff v ∘ T) A Q S) :
    ∀ᶠ n in u,∀ i,f i n=A (i+h n) ∧ g i n=Q (i+h n) := by
  have l : Cubic A Q := SigmaTone.link c.step
  have b := cubic V f g s.one s.span (s.cubes l)
  have ini : ∀ᶠ n in u,∀ i : Fin (r+1),f i.val n=A (i.val+h n) ∧ g i.val n=Q (i.val+h n) :=
    eventually_all.mpr fun i => s.matchAt i.val
  have x := light c.tend V (fun i => (s.span i).1)
    (ready (h:=h) c.left fun i => (s.matchAt i).mono fun _ a => a.1) 1
  have y := light c.tend V (fun i => (s.span i).2)
    (ready (h:=h) c.right fun i => (s.matchAt i).mono fun _ a => a.2) 1
  filter_upwards [s.pass c t.1,b,ini,x,y,whole c s] with n v₀ q₀ r p₀ s₀ t₀
  exact follow (z:=z) c t p q₀ (s.rule n) (fun i e => r ⟨i,Nat.lt_succ_of_le e⟩)
    v₀ p₀ s₀ t₀

theorem obstruct (c : Chain v N τ a q d) (p : Candidates (coeff v ∘ U) (coeff v ∘ T) A Q S)
    (w : S.Finite) (x : ∀ m,m< h m)
    (g : Echo h (coeff v ∘ U ∘ z) (coeff v ∘ T ∘ z) A Q) : False := by
  let u := hyperfilter ℕ
  have m : Tendsto (fun n : ℕ => n) u atTop := tendsto_id.mono_left Nat.hyperfilter_le_atTop
  have l : Tendsto h u atTop := tendsto_atTop.2 fun j =>
    (m.eventually (eventually_ge_atTop j)).mono fun n e => le_trans e (x n).le
  obtain ⟨k,D,t⟩ := tests c w
  obtain ⟨V,f,r,v',s⟩ := slice g m
  have e := realize (z:=z) s c t p
  have : FiniteDimensional (R v) (hull A) :=
    sampled V _ h l (fun i => (s.span i).1) (e.mono fun _ y i => (y i).1)
  have : FiniteDimensional (R v) (hull Q) :=
    sampled V _ h l (fun i => (s.span i).2) (e.mono fun _ y i => (y i).2)
  exact SigmaTone.impossible c.tend c.left c.right c.step

#print axioms realize
#print axioms obstruct
end
end SigmaLatch

/-! A product collision must use a listed base or a listed ratio. -/

namespace SigmaLatch
noncomputable section
open Filter Finset
open scoped Classical
open SigmaChord (Chain Slot source shift sample advance level read_sample)
open SigmaPipe (Hit value)
variable {M L d m i j k r : ℕ} {a q : ℕ → ℕ} {Z Y : Fin j → Slot r → ℚ} {B : Fin k → ℚ}

def test (a q : ℕ → ℕ) (c b : Slot r → ℚ) (B : Fin k → ℚ) (i : ℕ) :=
  (a (i+r):ℚ)*(q (i+r):ℚ)^2=value c (source a q i)*value b (source a q i)^2 →
    ∃ p,(q (i+r):ℚ)/value b (source a q i)=B p ∨ value b (source a q i)=B p

structure Fits (d M L : ℕ) (a q : ℕ → ℕ) (Z Y : Fin j → Slot r → ℚ) (B : Fin k → ℚ) : Prop where
  left : SigmaTone.PrimeBox d M L a
  right : SigmaTone.PrimeBox d M L q
  step : ∀ i< L,SigmaTone.Pair a q i
  rem : ∀ i≤ L,q i%3=2
  apply : ∀ i,i+r≤ L → ∃ z,Hit a q (Z z) (Y z) i
  bound : ∀ i,i+r≤ L → ∀ t,test a q (Z t) (Y t) B i

lemma Fits.cut (w : Fits d M L a q Z Y B) (e : m≤ L) : Fits d M m a q Z Y B :=
  ⟨fun _ t => w.left _ (t.trans e),fun _ t => w.right _ (t.trans e),
   fun _ t => w.step _ (t.trans_le e),fun _ t => w.rem _ (t.trans e),
   fun _ t => w.apply _ (t.trans e),fun _ t => w.bound _ (t.trans e)⟩

lemma Fits.shifted (w : Fits d M L a q Z Y B) (e : m+i+r≤ L) :
    (∃ z,Hit (shift a m) (shift q m) (Z z) (Y z) i) ∧
    ∀ t,test (shift a m) (shift q m) (Z t) (Y t) B i := by
  obtain ⟨z,h⟩ := w.apply _ e
  have s : (source (shift a m) (shift q m) i : Slot r → ℕ)=source a q (m+i) := by
    funext x
    rcases x with _|⟨t,_|_⟩ <;> simp only [source,shift,add_assoc]
  constructor
  · refine ⟨z,?_⟩
    rw [Hit,s]
    simpa only [Hit,shift,add_assoc] using h
  intro t
  rw [test,s]
  simpa only [test,shift,add_assoc] using w.bound _ e t

#print axioms Fits.cut
#print axioms Fits.shifted
end
end SigmaLatch

/-! A common bound on the number of base or ratio choices survives recurrent sampling. -/

namespace SigmaLatch
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R)
open SigmaTone (seq hull)
open SigmaChord (Chain Returns Slot view source)
open SigmaPipe (row coeff Hit Below Tested Slice Follows Cubic Echo cubic slice sampled value)
open SigmaHelm (Tests identify tests)
open SigmaMast (Light light ready whole)
variable {u v : Ultrafilter ℕ} {a q h τ N : ℕ → ℕ} {i j k m r d L : ℕ}
local notation "A" => seq v (view τ a)
local notation "Q" => seq v (view τ q)
variable {Z Y : Fin j → Slot r → R v}
variable {S : Set (R v)} {D : Fin k → ℕ → ℕ}
variable {z : ℕ → Fin j}
variable {U T : Fin j → ℕ → Slot r → ℚ}

theorem impossible (c : Chain v N τ a q d) (f : Returns v τ)
    (l : ∀ i n,U i (τ n)=U i n ∧ T i (τ n)=T i n) (B : Fin k → ℕ → ℚ)
    (p : ∀ i,∀ᶠ n in v,(∃ t,Hit (view τ a n) (view τ q n) (U t n) (T t n) i) ∧
      ∀ t,test (view τ a n) (view τ q n) (U t n) (T t n) (fun j => B j n) i) : False := by
  have t (i : ℕ) : ∃ z : Fin j,∀ᶠ n in v,
      Hit (view τ a n) (view τ q n) (U z n) (T z n) i := by
    obtain ⟨z,_,h⟩ := SigmaChord.select (s:=univ)
      (P:=fun n z => Hit (view τ a n) (view τ q n) (U z n) (T z n) i)
      (by simpa only [mem_univ,true_and] using (p i).mono fun _ w => w.1)
    exact ⟨z,h⟩
  choose z h using t
  let E : Fin k → R v := fun i => (B i:R v)
  have u₀ : Candidates (coeff v ∘ U) (coeff v ∘ T) A Q (Set.range E) := by
    intro i t e
    rw [Function.comp_apply,Function.comp_apply,SigmaPipe.row_read,SigmaPipe.row_read] at e
    rw [Function.comp_apply,SigmaPipe.row_read]
    have g : ∀ᶠ n in v,(view τ a n (i+r):ℚ)*(view τ q n (i+r):ℚ)^2=
        SigmaPipe.read τ a q (U t) i n*SigmaPipe.read τ a q (T t) i n^2 :=
      Germ.coe_eq.mp e
    have y : ∀ᶠ n in v,∃ j,(view τ q n (i+r):ℚ)/SigmaPipe.read τ a q (T t) i n=B j n ∨ SigmaPipe.read τ a q (T t) i n=B j n :=
      ((p i).and g).mono fun _ b => b.1.2 t b.2
    obtain ⟨j,_,w⟩ := SigmaChord.select (s:=univ)
      (P:=fun n j => (view τ q n (i+r):ℚ)/SigmaPipe.read τ a q (T t) i n=B j n ∨ SigmaPipe.read τ a q (T t) i n=B j n)
      (by simpa only [mem_univ,true_and] using y)
    rcases Ultrafilter.eventually_or.mp w with w|w
    · exact .inl ⟨j,(Germ.coe_eq.mpr w).symm⟩
    exact .inr ⟨j,(Germ.coe_eq.mpr w).symm⟩
  obtain ⟨g,b,e⟩ := SigmaPipe.repeats (c:=U ∘ z) (b:=T ∘ z) f (fun i => l (z i)) h
  exact obstruct (z:=z) c u₀ (Set.finite_range E) b e

#print axioms impossible
end
end SigmaLatch

/-! A bounded list of trial bases or base ratios gives a uniform length bound. -/

namespace SigmaLatch
noncomputable section
open Filter Finset
open scoped Classical
open SigmaChord (Chain Slot source shift sample advance level read_sample)
open SigmaPipe (Hit value)
variable {M L d m i j k r : ℕ} {a q : ℕ → ℕ} {Z Y : Fin j → Slot r → ℚ} {B : Fin k → ℚ}

def Cover (d r j k M L : ℕ) :=
  ∃ (a q : ℕ → ℕ) (Z Y : Fin j → Slot r → ℚ) (B : Fin k → ℚ),Fits d M L a q Z Y B

lemma threshold (d r j k : ℕ) : ∃ L,∀ M≥ L,¬ Cover d r j k M L := by
  by_contra! h
  unfold Cover at h
  choose M z x y Z Y B w using h
  obtain ⟨u,s,e⟩ := SigmaChord.positions
  have t : Tendsto (M ∘ level) u atTop :=
    tendsto_atTop.2 fun l => (e l).mono fun n v =>
      (le_trans (Nat.le_add_left l (SigmaChord.pos n)) v.le).trans (z _)
  have c : Chain u (M ∘ level) advance (sample x) (sample y) d := by
    refine ⟨t,fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_⟩
    · filter_upwards [e i] with n l
      rw [read_sample]
      exact (w (level n)).left _ l.le
    · filter_upwards [e i] with n l
      rw [read_sample]
      exact (w (level n)).right _ l.le
    · filter_upwards [e i] with n l
      rw [read_sample,read_sample]
      exact (w (level n)).step _ l
    · filter_upwards [e i] with n l
      rw [read_sample]
      exact (w (level n)).rem _ l.le
  refine impossible (U:=fun i n => Z (level n) i) (T:=fun i n => Y (level n) i)
    c s (fun i n => ?_) (fun i n => B (level n) i) (fun i => ?_)
  · simp only [advance,level,Nat.unpair_pair,and_self]
  filter_upwards [e (i+r)] with n l
  rw [read_sample,read_sample]
  exact (w (level n)).shifted (by omega)

theorem switching (d r j k : ℕ) :
    ∃ B,∀ M L,Cover d r j k M L → L ≤ B := by
  obtain ⟨t,s⟩ := threshold d r j k
  refine ⟨max t (t^d*(t^d)^2),fun M L h => ?_⟩
  obtain ⟨a,q,Z,Y,B,w⟩ := h
  rcases le_total M t with y|y
  · have m := Nat.pow_le_pow_left y d
    exact (SigmaTone.short_box w.left w.right w.step).trans
      ((Nat.mul_le_mul m (Nat.pow_le_pow_left m 2)).trans (le_max_right _ _))
  rcases le_total L t with z|z
  · exact z.trans (le_max_left _ _)
  exact (s M y ⟨a,q,Z,Y,B,w.cut z⟩).elim

#print axioms threshold
#print axioms switching
end
end SigmaLatch
