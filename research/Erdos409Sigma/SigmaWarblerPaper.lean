import SigmaSwiftPaper
import SigmaWagtailPaper
import SigmaPipitPaper

/-! The factor complexity of a bounded simple tail of a counterexample to the sigma problem grows faster than linearly. -/

/-! The centers of cofactor factors obey the short-return rule. -/

namespace SigmaWarbler
noncomputable section
open Finset SigmaExtension SigmaBlocks SigmaWagtail
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith (height)
open Real (log)
variable {B J K L M m n k i j t d r a : ℕ}
variable {c x f : ℕ → ℕ}
variable {u : ℕ → Tag (K+2) B} {C : Tag (K+2) B → ℚ}

lemma rule (h : Large c) : Rule c (SigmaBlocks.center c) := by
  refine centers (D:=bottom c) (A:=topCoeff c) (Y:=bias c)
    (fun _ => rfl) ?_ (fun i r s => (SigmaPeriod.split c i r s).2.2) (fun i _ e => strict h i e)
  exact fun i j r t => SigmaPeriod.equal_prefix (c:=c) (f:=c) (i:=i) (j:=j) (n:=r) t

lemma divides (c : ℕ → ℕ) (h : i ≤ j) : bottom c 0 i ∣ bottom c 0 j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [(SigmaPeriod.split c 0 i d).1]
  exact Nat.dvd_mul_right ..

lemma positive (h : Rows x c M) (o : 0 < x 0) (e : i ≤ M) :
    topCoeff c 0 i ≤ bottom c 0 i*x i := by
  have a := composed (y:=x) (c:=c) (R:=ℕ) 0 i
    (fun k hk => h _ (by omega : 0+k < M))
  simp only [Nat.zero_add,Nat.cast_id] at a
  rw [a]
  exact (Nat.le_mul_of_pos_right _ o).trans (Nat.le_add_right ..)

lemma travel (h : Large c) (y : Rows x c M)
    (w : Schedule (SigmaBlocks.center c) f M n K B u C) (i : ℕ) :
    normed c (f (i+1))*(x (f (i+1))+C (u i))=normed c (f i)*(x (f i)+C (u i)) := by
  rw [w.score]
  have e := w.inc (Nat.le_succ i)
  rcases lt_or_eq_of_le e with p|p
  · have q := run_once (i:=f i) h y (Nat.sub_pos_of_lt p)
      (by rw [Nat.add_sub_of_le e];exact w.last _)
    rwa [Nat.add_sub_of_le e] at q
  rw [p]

#print axioms rule
#print axioms divides
#print axioms positive
#print axioms travel
end
end SigmaWarbler

/-! The height bound for every center depends only on the cofactor and complexity bounds. -/

namespace SigmaWarbler
noncomputable section
open Finset SigmaExtension SigmaBlocks SigmaWagtail
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)
variable {B J K L M m n k i j t d r a : ℕ}
variable {c x f : ℕ → ℕ}
variable {u : ℕ → Tag (K+2) B} {C : Tag (K+2) B → ℚ}

def exponent (B K J : ℕ) := B+B*(K+1)*4*6+J

lemma active (B K J : ℕ) : B ≤ exponent B K J ∧ B*(K+1)*4 ≤ exponent B K J ∧
    J ≤ exponent B K J := by unfold exponent;omega

lemma small_center (p : Large c) (b : Bounded c B) (h : 0 < r)
    (e : r ≤ (K+1)*n) (J : ℕ) :
    height (SigmaBlocks.center c i r) ≤ (exponent B K J:ℝ)*log ((2^n:ℕ):ℝ) := by
  have u := SigmaPipit.upper_bound b (J:=B*(K+1)*4) le_rfl i e
  have y : bottom c i r ≤ (2^n)^(B*(K+1)*4) :=
    (Nat.le_self_pow (by decide : 4≠0) _).trans u
  have a := Nat.pow_le_pow_left y 6
  rw [←pow_mul] at a
  have v := a.trans (Nat.pow_le_pow_right (by positivity : 0 < 2^n)
    (show B*(K+1)*4*6 ≤ exponent B K J from by unfold exponent;omega))
  have w := SigmaUltralog.log_le_nat (pow_pos (integrals p i r).1 6) v
  rw [Nat.cast_pow _ 6,Nat.cast_pow _ (exponent B K J),Real.log_pow _ (exponent B K J)] at w
  exact (center_cost p i h).trans w

lemma height_table (p : Large c) (b : Bounded c B)
    (w : Schedule (SigmaBlocks.center c) f M n K B u C)
    (J : ℕ) (z : Tag (K+2) B) :
    0 ≤ C z ∧ height (C z) ≤ (exponent B K J:ℝ)*log ((2^n:ℕ):ℝ) := by
  rcases w.data z with e|⟨i,r,h,v,e⟩
  · rw [e,height_zero]
    exact ⟨le_rfl,mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast
      (show 1 ≤ 2^n from Nat.one_le_pow _ _ (by decide))))⟩
  rw [e]
  exact ⟨(center_pos p _ h).le,small_center p b h v J⟩

lemma growth (b : Bounded c B) (w : Schedule (SigmaBlocks.center c) f M n K B u C)
    (J i : ℕ) : bottom c 0 (f i)^4 ≤ (2^n)^(exponent B K J*i) :=
  SigmaPipit.upper_bound b
    (by rw [show B*((K+1)*i)*4=B*(K+1)*4*i by ring]
        exact Nat.mul_le_mul_right i (active B K J).2.1) 0 (w.upper i)

#print axioms active
#print axioms small_center
#print axioms height_table
#print axioms growth
end
end SigmaWarbler

/-! A schedule cut from a simple cofactor path gives an integral path with a small table of centers. -/

namespace SigmaWarbler
noncomputable section
open Finset SigmaExtension SigmaBlocks SigmaWagtail
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)
variable {B J K L M m n k i j t d r a : ℕ}
variable {c x f : ℕ → ℕ}
variable {u : ℕ → Tag (K+2) B} {C : Tag (K+2) B → ℚ}

def path (c x f : ℕ → ℕ) (n : ℕ) (u : ℕ → Tag (K+2) B) (C : Tag (K+2) B → ℚ) :
    SigmaSwift.Data (Tag (K+2) B) where
  scale := 2^n
  D i := bottom c 0 (f i)
  A i := topCoeff c 0 (f i)
  X i := x (f i)
  j := u
  c := C

theorem run (p : Large c) (b : Bounded c B) (y : Clean c) (r : Rows x c M)
    (w : Schedule (SigmaBlocks.center c) f M n K B u C)
    (o : 0 < x 0) (a : x 0 ≤ (2^n)^J) (e : m*n ≤ M) :
    SigmaSwift.Run (path c x f n u C) (B^2).factorial (exponent B K J) (2*(K+2)) m := by
  have d (i) := integrals p 0 (f i)
  have h (i) := growth b w J i
  obtain ⟨q,_,v⟩ := active B K J
  refine ⟨?_,height_table p b w J,?_,?_,fun _ _ _ _ => SigmaPipit.cop y _ _ _ _,
    fun i j m _ => divides c (w.inc m),?_,fun i _ => positive r o (w.last i),
    fun i _ => travel p r w i⟩
  · simp only [path,w.first]
    exact a.trans (Nat.pow_le_pow_right (by positivity) v)
  · intro i _
    exact ⟨(d i).1,(Nat.le_self_pow (by decide : 4≠0) _).trans (h i),
      SigmaBlocks.support (i:=0) (n:=f i) b (Or.inl rfl)⟩
  · intro i _
    exact ⟨(d i).1.trans_le (d i).2.1,(d i).2.2.1.trans
      ((Nat.pow_le_pow_right (d i).1 (by decide : 2 ≤ 4)).trans (h i)),
      SigmaBlocks.support (i:=0) (n:=f i) b (Or.inr rfl)⟩
  intro t i g s
  have l : t ≤ m := (Nat.le_mul_of_pos_right _ (by omega : 0 < 2*(K+2))).trans (g.trans s)
  have z := w.lower g ((Nat.mul_le_mul_right n l).trans e)
  have a := SigmaPipit.stretch p b q 0 (f i)
  have y : (2^n)^t ≤ 2^f i := by
    rw [←pow_mul,mul_comm n]
    exact Nat.pow_le_pow_right (by decide) z
  exact ⟨y.trans a.1,(Nat.mul_le_mul_right _ y).trans a.2⟩

#print axioms path
#print axioms run
end
end SigmaWarbler

/-! More than linearly many factors already occur among the first linearly many positions. -/

namespace SigmaWarbler
noncomputable section
open Finset SigmaExtension SigmaBlocks SigmaWagtail
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)
variable {B J K L M m n k i j t d r a : ℕ}
variable {c x f : ℕ → ℕ}
variable {u : ℕ → Tag (K+2) B} {C : Tag (K+2) B → ℚ}

theorem triples (B K J : ℕ) :
    ∃ R : ℕ,0 < R ∧ ∀ {c x : ℕ → ℕ} {n M : ℕ},R ≤ n → R*n ≤ M →
      Large c → Bounded c B → Clean c → Rows x c M → 0 < x 0 →
      x 0 ≤ (2^n)^J → K*n < (nodes c M (3*n)).card := by
  obtain ⟨m,g⟩ := SigmaSwift.uniform (Tag (K+2) B) (B^2).factorial (exponent B K J)
    (2*(K+2))
  refine ⟨m+1,by omega,?_⟩
  intro c x n M s r p b y v o h
  by_contra! a
  obtain ⟨f,u,C,w⟩ := parse (rule p) (by omega : 0 < n) (fun i => (b i).2) a
  exact g _ ((Nat.le_of_succ_le s).trans (Nat.lt_two_pow_self.le))
    (run p b y v w o h ((Nat.mul_le_mul_right n (Nat.le_succ _)).trans r))

theorem complexity (B K J : ℕ) :
    ∃ R : ℕ,0 < R ∧ ∀ {c x : ℕ → ℕ} {n M : ℕ},R ≤ n → R*n ≤ M →
      Large c → Bounded c B → Clean c → Rows x c M → 0 < x 0 →
      x 0 ≤ (2^n)^J → K*n < (nodes c M n).card := by
  obtain ⟨R,p,g⟩ := triples B (K*5) (5*J)
  refine ⟨3*R,by omega,?_⟩
  intro c x n M s r y b v w o h
  have t : n ≤ 5*(n/3) := by omega
  have q : R*(n/3) ≤ M :=
    (Nat.mul_le_mul (by omega : R ≤ 3*R) (Nat.div_le_self n 3)).trans r
  have a : (2^n)^J ≤ (2^(n/3))^(5*J) := by
    rw [←pow_mul,←pow_mul,←mul_assoc,mul_comm (n/3)]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right J t)
  have u := g (by omega : R ≤ n/3) q y b v w o (h.trans a)
  rw [mul_assoc] at u
  exact ((Nat.mul_le_mul_left K t).trans_lt u).trans_le
    (SigmaWagtail.mono c M (by omega : 3*(n/3) ≤ n))

#print axioms triples
#print axioms complexity
end
end SigmaWarbler

/-! Transfer the complexity bound to the actual cofactor itinerary on any simple window. -/

namespace SigmaWarbler
noncomputable section
open Finset SigmaExtension SigmaBlocks SigmaWagtail
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)
variable {B J K L M m n k i j t d r a : ℕ}
variable {c x f : ℕ → ℕ}
variable {u : ℕ → Tag (K+2) B} {C : Tag (K+2) B → ℚ}

lemma transport {q : ℕ → ℕ} (e : ∀ i < M+n,c i=q i) : nodes c M n=nodes q M n := by
  apply image_congr
  intro i h
  have z := mem_range.mp h
  funext t
  by_cases p : t < n
  · simp only [key,cut,ite_eq_left p,e (i+t) (by omega)]
  simp only [key,cut,ite_eq_right p]

theorem window_bound (B K J : ℕ) :
    ∃ R : ℕ,0 < R ∧ ∀ {x : ℕ → ℕ} {a n M : ℕ},R ≤ n → R*n ≤ M →
      Orbit x → Window x a (M+n) B → x a ≤ (2^n)^J →
      K*n < (nodes (SigmaBlocks.letters x a) M n).card := by
  obtain ⟨R,p,w⟩ := complexity B K J
  refine ⟨R,p,?_⟩
  intro x a n M y t o h v
  obtain ⟨c,g,b,r,e,s⟩ := SigmaBlocks.window o h (by omega)
  have z : Rows (fun i => x (a+i)) c M :=
    fun i hi => simple_rows g s i (by omega)
  rw [transport e]
  exact w y t g b r z (Nat.zero_lt_of_lt (o.pos _)) (by simpa using v)

def Rich (x : ℕ → ℕ) :=
  ∀ B K J : ℕ,∃ R : ℕ,0 < R ∧ ∀ a n : ℕ,R ≤ n →
    Window x a (R*n+n) B → x a ≤ (2^n)^J →
    K*n < (nodes (SigmaBlocks.letters x a) (R*n) n).card

theorem rich (o : Orbit x) : Rich x := by
  intro B K J
  obtain ⟨R,p,g⟩ := window_bound B K J
  exact ⟨R,p,fun _ _ h => g h le_rfl o⟩

#print axioms transport
#print axioms window_bound
#print axioms rich
end
end SigmaWarbler

/-! On an infinite simple tail the usual factor complexity divided by the length tends to infinity. -/

namespace SigmaWarbler
noncomputable section
open Finset SigmaExtension SigmaBlocks SigmaWagtail
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)
variable {B J K L M m n k i j t d r a : ℕ}
variable {c x f : ℕ → ℕ}
variable {u : ℕ → Tag (K+2) B} {C : Tag (K+2) B → ℚ}
open Filter

def factors (c : ℕ → ℕ) (n : ℕ) := (Set.range (key c n)).ncard

lemma finite (b : ∀ i,c i ≤ B) (n : ℕ) : (Set.range (key c n)).Finite := by
  let v : (Fin n → Fin (B+1)) → Word := fun w t => if h : t < n then (w ⟨t,h⟩).val else 0
  apply (Set.finite_range v).subset
  rintro _ ⟨i,rfl⟩
  refine ⟨fun t => ⟨c (i+t.val),Nat.lt_succ_of_le (b _)⟩,?_⟩
  funext t
  by_cases p : t < n <;> simp [v,key,cut,p]

lemma below (b : ∀ i,c i ≤ B) (M n : ℕ) : (nodes c M n).card ≤ factors c n := by
  rw [←Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun w h => by
    obtain ⟨i,_,e⟩ := came h
    exact ⟨i,e⟩) (finite b n)

def Superlinear (c : ℕ → ℕ) :=
  Tendsto (fun n : ℕ => (factors c n:ℝ)/n) atTop atTop

theorem superlinear (r : Rich x) (h : ∀ i,Good B (x (a+i))) :
    Superlinear (SigmaBlocks.letters x a) := by
  apply tendsto_atTop.mpr
  intro y
  obtain ⟨K,k⟩ := exists_nat_gt y
  obtain ⟨R,p,g⟩ := r B K 1
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop (x a)] with n v t
  have u := g a n v (fun i _ => h i) (by rw [pow_one];exact t.trans Nat.lt_two_pow_self.le)
  have b : ∀ i,SigmaBlocks.letters x a i ≤ B := fun i => (h i).2.2
  have d := u.trans_le (below b _ _)
  apply k.le.trans
  rw [le_div_iff₀ (by exact_mod_cast p.trans_le v : 0 < (n:ℝ))]
  exact_mod_cast d.le

#print axioms finite
#print axioms below
#print axioms superlinear
end
end SigmaWarbler

/-! A low-complexity simple tail supplies the squarefree term required by the original reduction. -/

namespace SigmaWarbler
noncomputable section
open Finset SigmaExtension SigmaBlocks SigmaWagtail
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)
variable {B J K L M m n k i j t d r a : ℕ}
variable {c x f : ℕ → ℕ}
variable {u : ℕ → Tag (K+2) B} {C : Tag (K+2) B → ℚ}
open Filter

theorem direct (z : ℕ) (hz : 1 < z)
    (ok : ∀ i a b : ℕ,(fun m : ℕ => σ 1 m-1)^[i] z=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) :
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] z
    (∃ i,Squarefree (x i)) ∨ (Rich x ∧ ∀ a B : ℕ,
      (∀ i,Good B (x (a+i))) → Superlinear (SigmaBlocks.letters x a)) := by
  intro x
  by_cases done : ∃ i,Squarefree (x i)
  · exact Or.inl done
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1 < x i := by
    induction i with
    | zero => exact hz
    | succ i ih => rw [step];have := sigma_ge ih;omega
  have o : Orbit x := ⟨gt,fun i pr => done ⟨i,pr.squarefree⟩,ok,step⟩
  exact Or.inr ⟨rich o,fun _ _ => superlinear (rich o)⟩

theorem low_tail (z : ℕ) (hz : 1 < z)
    (ok : ∀ i a b : ℕ,(fun m : ℕ => σ 1 m-1)^[i] z=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) :
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] z
    (∀ i,Good B (x (a+i))) →
    (∃ᶠ n in atTop,factors (SigmaBlocks.letters x a) n ≤ K*n) →
    ∃ i,Squarefree (x i) := by
  intro x g h
  rcases direct z hz ok with e|⟨_,w⟩
  · exact e
  obtain ⟨n,r,y,q⟩ := (h.and_eventually
    (((w a B g).eventually (eventually_gt_atTop (K:ℝ))).and (eventually_gt_atTop 0))).exists
  have t := (lt_div_iff₀ (by exact_mod_cast q : 0 < (n:ℝ))).mp y
  exact (t.not_ge (by exact_mod_cast r)).elim

#print axioms direct
#print axioms low_tail
end
end SigmaWarbler
