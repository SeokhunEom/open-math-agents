import SigmaRailPaper

/-! A stable nonconstant denominator gives a single pole and a bounded numerator degree. -/

/-! Clear denominators before comparing the poles of consecutive rational functions. -/

namespace SigmaDock
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaRail (line line_ne comp_ne degree length main root_count phi phi_ne no_roots
  shift shifted gain offset Charts constant scaled)
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}
local notation "inc" => algebraMap F[X] (RatFunc F)
variable {s t : RatFunc F} {G : ℕ → RatFunc F} {M B : ℕ → F}

def transfer (s : RatFunc F) := (s.num+s.denom)*phi F-s.denom

def Edge (s t : RatFunc F) (m b : F) :=
  t.num.comp (line m b)*line m b^2*s.denom=t.denom.comp (line m b)*transfer s

lemma cross (h : m≠0) (w : shift h b t=gain m b*s+offset m b) : Edge s t m b := by
  have r := RatFunc.algebraMap_ne_zero (pow_ne_zero 2 (line_ne h b))
  have k := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero s)
  have z := RatFunc.algebraMap_ne_zero (comp_ne h b (RatFunc.denom_ne_zero t))
  rw [shifted,gain,offset,←RatFunc.num_div_denom s] at w
  unfold Edge transfer
  apply IsFractionRing.injective F[X] (RatFunc F)
  simp only [map_mul,map_sub,map_add]
  rw [map_sub,map_one] at w
  field_simp at w
  linear_combination w

lemma edge (c : Charts G M B) (i : ℕ) : Edge (G i) (G (i+1)) (M i) (B i) :=
  cross (c.nz i) (c.link i)

lemma coprime (s : RatFunc F) (m b : F) :
    IsCoprime (s.num.comp (line m b)) (s.denom.comp (line m b)) :=
  (RatFunc.isCoprime_num_denom s).map (compRingHom _)

lemma Edge.outgoing (w : Edge s t m b) :
    t.denom.comp (line m b) ∣ line m b^2*s.denom := by
  apply (coprime t m b).symm.dvd_of_dvd_mul_left
  rw [←mul_assoc,w]
  exact dvd_mul_right _ _

lemma Edge.incoming (w : Edge s t m b) :
    s.denom ∣ t.denom.comp (line m b)*phi F := by
  apply (RatFunc.isCoprime_num_denom s).symm.dvd_of_dvd_mul_left
  refine ⟨t.num.comp (line m b)*line m b^2-t.denom.comp (line m b)*(phi F-1),?_⟩
  unfold Edge transfer at w
  linear_combination -w

#print axioms cross
#print axioms edge
#print axioms coprime
#print axioms Edge.outgoing
#print axioms Edge.incoming
end
end SigmaDock

/-! Once the number of rational poles stops growing each next denominator divides the preceding one after pullback. -/

namespace SigmaDock
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaRail (line line_ne comp_ne degree length main root_count phi phi_ne no_roots
  shift shifted gain offset Charts constant scaled)
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}
local notation "inc" => algebraMap F[X] (RatFunc F)
variable {s t : RatFunc F} {G : ℕ → RatFunc F} {M B : ℕ → F}

lemma prime_line (h : m≠0) (b : F) : Irreducible (line m b) :=
  irreducible_of_degree_eq_one (by rw [degree_eq_natDegree (line_ne h b),degree h];rfl)

lemma clean (h : m≠0) (b : F) (z : p≠0) (k : p.roots.card=0) :
    IsCoprime (line m b^2) p := by
  apply IsCoprime.pow_left
  apply (prime_line h b).coprime_iff_not_dvd.mpr
  rintro ⟨e,rfl⟩
  rw [roots_mul z,line,roots_C_mul_X_add_C b h,Multiset.card_add,Multiset.card_singleton] at k
  omega

variable [LinearOrder F] [IsStrictOrderedRing F]

lemma residual (h : m≠0) (w : Edge s t m b) :
    ∃ p : F[X],p≠0 ∧ t.denom.comp (line m b)*phi F=s.denom*p ∧
      t.denom.roots.card=s.denom.roots.card+p.roots.card := by
  obtain ⟨u,z⟩ := w.incoming
  have g := mul_ne_zero (comp_ne h b (RatFunc.denom_ne_zero t)) (phi_ne F)
  have k : s.denom*u≠0 := z ▸ g
  refine ⟨u,right_ne_zero_of_mul k,z,?_⟩
  have d := congrArg (fun v : F[X] => v.roots.card) z
  rw [roots_mul g,roots_mul k,Multiset.card_add,Multiset.card_add,root_count h,
    no_roots,Multiset.card_zero,add_zero] at d
  exact d

lemma divides (h : m≠0) (w : Edge s t m b)
    (z : t.denom.roots.card=s.denom.roots.card) : t.denom.comp (line m b)∣s.denom := by
  obtain ⟨u,g,k,d⟩ := residual h w
  obtain ⟨x,y,l⟩ := clean h b g (by omega)
  have a : t.denom.comp (line m b) ∣ u*s.denom :=
    by rw [mul_comm,←k];exact dvd_mul_right _ _
  have r := dvd_add (dvd_mul_of_dvd_right w.outgoing x) (dvd_mul_of_dvd_right a y)
  rwa [←mul_assoc,←mul_assoc,←add_mul,l,one_mul] at r

#print axioms prime_line
#print axioms clean
#print axioms residual
#print axioms divides
end
end SigmaDock

/-! After a finite initial segment all denominators are transported unchanged up to the leading coefficient. -/

namespace SigmaDock
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaRail (line line_ne comp_ne degree length main root_count phi phi_ne no_roots
  shift shifted gain offset Charts constant scaled)
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}
local notation "inc" => algebraMap F[X] (RatFunc F)
variable {s t : RatFunc F} {G : ℕ → RatFunc F} {M B : ℕ → F}

def Stable (G : ℕ → RatFunc F) (M B : ℕ → F) (d : ℕ) : Prop :=
  (∀ i,(G i).denom.natDegree=d) ∧
  ∀ i,(G (i+1)).denom.comp (line (M i) (B i))=C (M i^d)*(G i).denom

lemma tail_range {A : Type} {f : ℕ → A} (z : (Set.range f).Finite) (n : ℕ) :
    (Set.range (fun i => f (n+i))).Finite :=
  z.subset fun _ ⟨i,w⟩ => ⟨n+i,w⟩

lemma tail (c : Charts G M B) (n : ℕ) :
    Charts (fun i => G (n+i)) (fun i => M (n+i)) (fun i => B (n+i)) :=
  ⟨tail_range c.finite n,tail_range c.slopes n,tail_range c.shifts n,fun i => c.nz _,
    fun i => by rw [←add_assoc];exact c.link _⟩

lemma fixed (c : Charts G M B)
    (z : ∀ i,(G (i+1)).denom.comp (line (M i) (B i))∣(G i).denom) :
    ∃ n d,Stable (fun i => G (n+i)) (fun i => M (n+i)) (fun i => B (n+i)) d := by
  have w (i) : -((G i).denom.natDegree:ℤ) ≤ -((G (i+1)).denom.natDegree:ℤ) := by
    have k := natDegree_le_of_dvd (z i) (RatFunc.denom_ne_zero _)
    rw [length (c.nz i)] at k
    omega
  obtain ⟨n,k⟩ := constant c.finite (fun s => -(s.denom.natDegree:ℤ)) w
  have g (i) : (G (n+i)).denom.natDegree=(G n).denom.natDegree := by
    have t := k (n+i) (by omega)
    omega
  refine ⟨n,_,g,?_⟩
  intro i
  simp only [←add_assoc]
  have e := g (i+1)
  rw [←add_assoc] at e
  have a := z (n+i)
  have b := RatFunc.monic_denom (G (n+i+1))
  apply eq_of_dvd_of_natDegree_le_of_leadingCoeff
  · exact dvd_mul_of_dvd_right a _
  · rw [length (c.nz _),e]
    exact (natDegree_C_mul_le _ _).trans (g i).le
  · rw [leadingCoeff_mul,leadingCoeff_C,(RatFunc.monic_denom _).leadingCoeff,
      main (c.nz _),b.leadingCoeff,e,mul_one,one_mul]

#print axioms tail_range
#print axioms tail
#print axioms fixed
end
end SigmaDock

/-! On a tail the link becomes an identity of polynomials with common denominator up to scalar. -/

namespace SigmaDock
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaRail (line line_ne comp_ne degree length main root_count phi phi_ne no_roots
  shift shifted gain offset Charts constant scaled)
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}
local notation "inc" => algebraMap F[X] (RatFunc F)
variable {s t : RatFunc F} {G : ℕ → RatFunc F} {M B : ℕ → F}
variable [LinearOrder F] [IsStrictOrderedRing F]

theorem stabilize (c : Charts G M B) :
    ∃ n d,Stable (fun i => G (n+i)) (fun i => M (n+i)) (fun i => B (n+i)) d := by
  obtain ⟨n,k⟩ := constant c.finite (fun s => s.denom.roots.card) (fun i => by
    obtain ⟨p,_,_,r⟩ := residual (c.nz i) (edge c i)
    exact (Nat.le_add_right _ _).trans_eq r.symm)
  have w := tail c n
  have z (i : ℕ) := divides (w.nz i) (edge w i)
    ((k (n+(i+1)) (by omega)).trans (k (n+i) (by omega)).symm)
  obtain ⟨t,d,g⟩ := fixed w z
  exact ⟨n+t,d,by simpa only [add_assoc] using g⟩

#print axioms stabilize
end
end SigmaDock

/-! The stable identity rules out a pole at the origin and transports denominator centers. -/

namespace SigmaDock
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaRail (line line_ne comp_ne degree length main root_count phi phi_ne no_roots
  shift shifted gain offset Charts constant scaled)
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}
local notation "inc" => algebraMap F[X] (RatFunc F)
variable {s t : RatFunc F} {G : ℕ → RatFunc F} {M B : ℕ → F}
open SigmaRail (hub translate)
variable {d i : ℕ}

lemma update (c : Charts G M B) (s : Stable G M B d) (i : ℕ) :
    (G (i+1)).num.comp (line (M i) (B i))*line (M i) (B i)^2=C (M i^d)*transfer (G i) := by
  apply mul_right_cancel₀ (RatFunc.denom_ne_zero (G i))
  rw [edge c i,s.2]
  ring

lemma separate {p q : F[X]} (w : IsCoprime p q) (h : q.eval x=0) : p.eval x ≠ 0 := by
  have l := (w.map (evalRingHom x)).ne_zero_or_ne_zero
  exact l.resolve_right (not_not.mpr h)

lemma origin [LinearOrder F] [IsStrictOrderedRing F] (c : Charts G M B)
    (s : Stable G M B d) (i : ℕ) : (G (i+1)).denom.eval 0≠0 := by
  intro k
  let x := -(B i/M i)
  have a : (line (M i) (B i)).eval x=0 := by
    simp only [line,eval_add,eval_mul,eval_C,eval_X,x,mul_neg,mul_div_cancel₀ _ (c.nz i),neg_add_cancel]
  have g := congrArg (eval x) (s.2 i)
  rw [eval_comp,a,k,eval_mul,eval_C] at g
  have z := (mul_eq_zero.mp g.symm).resolve_left (pow_ne_zero _ (c.nz i))
  have p : (phi F).eval x ≠ 0 := by
    intro l
    have t := (mem_roots (phi_ne F) (a:=x)).mpr l
    rw [no_roots] at t
    exact Multiset.notMem_zero _ t
  have r := congrArg (eval x) (update c s i)
  rw [eval_mul,eval_pow,a,zero_pow (by decide : 2≠0),mul_zero,eval_mul,eval_C,transfer,
    eval_sub,eval_mul,eval_add,z,add_zero,sub_zero] at r
  exact mul_ne_zero (pow_ne_zero _ (c.nz i))
    (mul_ne_zero (separate (RatFunc.isCoprime_num_denom _) z) p) r.symm

lemma centers [CharZero F] (c : Charts G M B) (s : Stable G M B d) (g : 0< d) (i : ℕ) :
    hub (G (i+1)).denom=M i*hub (G i).denom+B i := by
  apply translate (c.nz i) (RatFunc.monic_denom _) (by rwa [s.1]) (by rw [s.1,s.1])
  rw [s.1]
  exact s.2 i

#print axioms update
#print axioms separate
#print axioms origin
#print axioms centers
end
end SigmaDock

/-! Record the specialization and the finite visits to every prescribed base value. -/

namespace SigmaDock
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaRail (line line_ne comp_ne degree length main root_count phi phi_ne no_roots
  shift shifted gain offset Charts constant scaled)
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}
local notation "inc" => algebraMap F[X] (RatFunc F)
variable {s t : RatFunc F} {G : ℕ → RatFunc F} {M B : ℕ → F}
open SigmaRail (hub translate)
variable {d i : ℕ}
open SigmaQuay (send send_poly)
variable {K : Type} [Field K] [Algebra F K] {Q A : ℕ → K}

structure Path (G : ℕ → RatFunc F) (M B : ℕ → F) (Q A : ℕ → K) : Prop
    extends Charts G M B where
  free : ∀ i,Transcendental F (Q i)
  hit : ∀ S : Set K,S.Finite → {i | Q i∈S}.Finite
  step : ∀ i,Q (i+1)=algebraMap F K (M i)*Q i+algebraMap F K (B i)
  atQ : ∀ i,send (free i) (G i)=A i

lemma Path.later (c : Path G M B Q A) (n : ℕ) :
    Path (fun i => G (n+i)) (fun i => M (n+i)) (fun i => B (n+i))
      (fun i => Q (n+i)) (fun i => A (n+i)) := by
  refine ⟨tail c.toCharts n,fun i => c.free _,fun S h => ?_,fun i => ?_,fun i => c.atQ _⟩
  · exact (c.hit S h).preimage (f:=fun i => n+i) (fun _ _ _ _ e => Nat.add_left_cancel e)
  simp only [←add_assoc]
  exact c.step _

lemma Path.evaluate (c : Path G M B Q A) (i : ℕ) :
    aeval (Q i) (G i).num=A i*aeval (Q i) (G i).denom := by
  have z := c.atQ i
  rw [←RatFunc.num_div_denom (G i),map_div₀,send_poly,send_poly] at z
  apply (div_eq_iff ?_).mp z
  exact fun h => c.free i ⟨_,RatFunc.denom_ne_zero (G i),h⟩

lemma Path.infinite (c : Path G M B Q A) : (Set.range Q).Infinite := by
  intro w
  exact Set.infinite_univ (α:=ℕ) ((c.hit _ w).subset fun i _ => ⟨i,rfl⟩)

lemma infinite_label {D : Type} {f : ℕ → D} (h : (Set.range f).Finite) :
    ∃ y ∈ Set.range f,{i | f i=y}.Infinite := by
  by_contra! b
  have v := h.biUnion (fun y hy => b y hy)
  exact Set.infinite_univ (α:=ℕ) (v.subset fun i _ =>
    Set.mem_biUnion ⟨i,rfl⟩ rfl)

#print axioms Path.later
#print axioms Path.evaluate
#print axioms Path.infinite
#print axioms infinite_label
end
end SigmaDock

/-! The displacement from the center is multiplied by the slope at each step. -/

namespace SigmaDock
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaRail (line line_ne comp_ne degree length main root_count phi phi_ne no_roots
  shift shifted gain offset Charts constant scaled)
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}
local notation "inc" => algebraMap F[X] (RatFunc F)
variable {s t : RatFunc F} {G : ℕ → RatFunc F} {M B : ℕ → F}
open SigmaRail (hub translate)
variable {d i : ℕ}
open SigmaQuay (send send_poly)
variable {K : Type} [Field K] [Algebra F K] {Q A : ℕ → K}

def delta (s : RatFunc F) (y : K) := y - algebraMap F K (hub s.denom)

lemma delta_ne {y : K} (e : Transcendental F y) (s : RatFunc F) : delta s y≠0 := by
  intro z
  exact e ⟨X-C (hub s.denom),X_sub_C_ne_zero _,by rw [map_sub,aeval_X,aeval_C];exact z⟩

lemma delta_step [CharZero F] (c : Path G M B Q A) (s : Stable G M B d) (g : 0< d)
    (i : ℕ) :
    delta (G (i+1)) (Q (i+1))=algebraMap F K (M i)*delta (G i) (Q i) := by
  rw [delta,c.step,centers c.toCharts s g,map_add,map_mul,delta]
  ring

lemma ratio [CharZero F] (c : Path G M B Q A) (s : Stable G M B d) (g : 0< d) :
    ∃ r : K,∀ i,aeval (Q i) (G i).denom=r*delta (G i) (Q i)^d := by
  refine ⟨aeval (Q 0) (G 0).denom/delta (G 0) (Q 0)^d,?_⟩
  intro i
  induction i with
  | zero => exact (div_mul_cancel₀ _ (pow_ne_zero _ (delta_ne (c.free _) _))).symm
  | succ i ih =>
    have u := congrArg (aeval (Q i)) (s.2 i)
    rw [aeval_comp,show aeval (Q i) (line (M i) (B i))=Q (i+1) by
      rw [line,map_add,map_mul,aeval_X,aeval_C,aeval_C,←c.step],map_mul,aeval_C,map_pow,ih] at u
    rw [u,delta_step c s g]
    ring

lemma Path.distinct (c : Path G M B Q A) (f : RatFunc F) {S : Set K}
    (z : S.Finite) : {i | delta f (Q i)∈S}.Finite := by
  apply (c.hit _ (z.image (fun y => y+algebraMap F K (hub f.denom)))).subset
  intro i h
  exact ⟨_,h,sub_add_cancel _ _⟩

#print axioms delta_ne
#print axioms delta_step
#print axioms ratio
#print axioms Path.distinct
end
end SigmaDock

/-! Recurrence of one chart forces the invariant ratio to be one and every stable denominator to have a single root. -/

namespace SigmaDock
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaRail (line line_ne comp_ne degree length main root_count phi phi_ne no_roots
  shift shifted gain offset Charts constant scaled)
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}
local notation "inc" => algebraMap F[X] (RatFunc F)
variable {s t : RatFunc F} {G : ℕ → RatFunc F} {M B : ℕ → F}
open SigmaRail (hub translate)
variable {d i : ℕ}
open SigmaQuay (send send_poly)
variable {K : Type} [Field K] [Algebra F K] {Q A : ℕ → K}

lemma identify (c : Path G M B Q A) {r : K}
    (w : ∀ i,aeval (Q i) (G i).denom=r*delta (G i) (Q i)^d) : r=1 := by
  obtain ⟨f,_,h⟩ := infinite_label c.finite
  let p := f.denom.map (algebraMap F K)
  let q := X-C (algebraMap F K (hub f.denom))
  have z : p-C r*q^d=0 := by
    by_contra k
    apply h
    apply (c.hit _ (p-C r*q^d).roots.toFinset.finite_toSet).subset
    intro i l
    change G i=f at l
    have g := w i
    rw [l] at g
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots k).mpr
    rw [IsRoot,eval_sub,eval_mul,eval_C,eval_pow]
    simp only [p,q,eval_sub,eval_C,eval_X,eval_map,←aeval_def]
    exact sub_eq_zero.mpr g
  have t := congrArg leadingCoeff (sub_eq_zero.mp z)
  have a : p.Monic := (RatFunc.monic_denom f).map _
  have b : q.Monic := monic_X_sub_C _
  rw [a.leadingCoeff,leadingCoeff_mul,leadingCoeff_C,(b.pow d).leadingCoeff,mul_one] at t
  exact t.symm

theorem single [CharZero F] (c : Path G M B Q A) (s : Stable G M B d) (g : 0< d)
    (i : ℕ) : (G i).denom=(X-C (hub (G i).denom))^d := by
  obtain ⟨r,h⟩ := ratio c s g
  apply transcendental_iff_injective.mp (c.free i)
  rw [h,identify c h,one_mul,map_pow,map_sub,aeval_X,aeval_C]
  rfl

#print axioms identify
#print axioms single
end
end SigmaDock

/-! A numerator of higher degree than its denominator controls the leading term of the link. -/

namespace SigmaDock
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaRail (line line_ne comp_ne degree length main root_count phi phi_ne no_roots
  shift shifted gain offset Charts constant scaled)
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}
local notation "inc" => algebraMap F[X] (RatFunc F)
variable {s t : RatFunc F} {G : ℕ → RatFunc F} {M B : ℕ → F}
open SigmaRail (hub translate)
variable {d i : ℕ}

lemma phi_top (F : Type) [Field F] : (phi F).natDegree=2 ∧ (phi F).leadingCoeff=1 := by
  have h : (X+1:F[X]).natDegree<(X^2:F[X]).natDegree := by
    rw [←C_1,natDegree_X_add_C,natDegree_X_pow]
    decide
  rw [phi,add_assoc,natDegree_add_eq_left_of_natDegree_lt h,
    leadingCoeff_add_of_degree_lt' (degree_lt_degree h),natDegree_X_pow,leadingCoeff_X_pow]
  exact ⟨rfl,rfl⟩

lemma high (h : s.denom.natDegree< s.num.natDegree) :
    (transfer s).natDegree=s.num.natDegree+2 ∧
    (transfer s).leadingCoeff=s.num.leadingCoeff := by
  have a := natDegree_add_eq_left_of_natDegree_lt h
  have k : s.num+s.denom≠0 := ne_zero_of_natDegree_gt (show 0<(s.num+s.denom).natDegree by omega)
  have z : ((s.num+s.denom)*phi F).natDegree=s.num.natDegree+2 := by
    rw [natDegree_mul k (phi_ne _),a,(phi_top _).1]
  have g : s.denom.natDegree<((s.num+s.denom)*phi F).natDegree := by omega
  rw [transfer,natDegree_sub_eq_left_of_natDegree_lt g,z,
    leadingCoeff_sub_of_degree_lt (degree_lt_degree g),leadingCoeff_mul,
    leadingCoeff_add_of_degree_lt' (degree_lt_degree h),(phi_top _).2,mul_one]
  exact ⟨rfl,rfl⟩

lemma preserve (c : Charts G M B) (s : Stable G M B d)
    (h : d<(G i).num.natDegree) :
    (G (i+1)).num.natDegree=(G i).num.natDegree ∧
    (G (i+1)).num.leadingCoeff*M i^((G i).num.natDegree+2)=
      M i^d*(G i).num.leadingCoeff := by
  obtain ⟨y,k⟩ := high (s:=G i) (by rwa [s.1])
  have w := update c s i
  have g := c.nz i
  have u := pow_ne_zero d g
  have p : transfer (G i)≠0 := ne_zero_of_natDegree_gt (by omega : 0<(transfer (G i)).natDegree)
  have a := w.symm ▸ (mul_ne_zero (C_ne_zero.mpr u) p)
  have z := congrArg natDegree w
  rw [natDegree_mul (left_ne_zero_of_mul a) (right_ne_zero_of_mul a),length g,
    natDegree_pow,degree g,natDegree_C_mul u,y] at z
  have t : (G (i+1)).num.natDegree=(G i).num.natDegree := by omega
  refine ⟨t,?_⟩
  have l := congrArg leadingCoeff w
  rw [leadingCoeff_mul,main g,leadingCoeff_pow,SigmaRail.top g,leadingCoeff_mul,
    leadingCoeff_C,k,t,mul_assoc,←pow_add] at l
  exact l

#print axioms phi_top
#print axioms high
#print axioms preserve
end
end SigmaDock

/-! A positive pole order and higher numerator degree would make a positive power of each displacement scale by finitely many factors. -/

namespace SigmaDock
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaRail (line line_ne comp_ne degree length main root_count phi phi_ne no_roots
  shift shifted gain offset Charts constant scaled)
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}
local notation "inc" => algebraMap F[X] (RatFunc F)
variable {s t : RatFunc F} {G : ℕ → RatFunc F} {M B : ℕ → F}
open SigmaRail (hub translate)
variable {d i : ℕ}
open SigmaQuay (send send_poly)
variable {K : Type} [Field K] [Algebra F K] {Q A : ℕ → K}

lemma advance (c : Charts G M B) (s : Stable G M B d) (h : d<(G 0).num.natDegree) :
    ∀ i,(G i).num.natDegree=(G 0).num.natDegree := by
  intro i
  induction i with
  | zero => rfl
  | succ i u => exact (preserve c s (i:=i) (by omega)).1.trans u

lemma excess (c : Charts G M B) (s : Stable G M B d) (h : d<(G 0).num.natDegree) (i : ℕ) :
    (G (i+1)).num.leadingCoeff*M i^((G 0).num.natDegree+2-d)=(G i).num.leadingCoeff := by
  have u := advance c s h i
  apply mul_right_cancel₀ (pow_ne_zero d (c.nz i))
  rw [mul_assoc,←pow_add,Nat.sub_add_cancel (by omega),←u,
    (preserve c s (i:=i) (by omega)).2,mul_comm]

lemma invariant [CharZero F] (c : Path G M B Q A) (s : Stable G M B d) (g : 0< d)
    (h : d<(G 0).num.natDegree) :
    ∃ (e : ℕ) (w : K),0< e ∧ ∀ i,
      algebraMap F K (G i).num.leadingCoeff*delta (G i) (Q i)^e=w := by
  let e := (G 0).num.natDegree+2-d
  refine ⟨e,algebraMap F K (G 0).num.leadingCoeff*delta (G 0) (Q 0)^e,
    by dsimp only [e];omega,?_⟩
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [delta_step c s g,mul_pow,←mul_assoc,←map_pow,←map_mul,excess c.toCharts s h]
    exact ih

lemma finite_power {b r : K} (h : b≠0) (u : 0< d) : {x : K | b*x^d=r}.Finite := by
  have z : C b * X^d-C r ≠ 0 := by
    intro p
    have k := congrArg natDegree (sub_eq_zero.mp p)
    rw [natDegree_C_mul h,natDegree_X_pow,natDegree_C] at k
    omega
  apply (C b * X^d-C r).roots.toFinset.finite_toSet.subset
  intro x t
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots z).mpr
  rw [IsRoot,eval_sub,eval_mul,eval_C,eval_pow,eval_X,eval_C]
  exact sub_eq_zero.mpr t

#print axioms advance
#print axioms excess
#print axioms invariant
#print axioms finite_power
end
end SigmaDock

/-! In the case of a genuine pole every numerator has degree at most the pole order. -/

namespace SigmaDock
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaRail (line line_ne comp_ne degree length main root_count phi phi_ne no_roots
  shift shifted gain offset Charts constant scaled)
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}
local notation "inc" => algebraMap F[X] (RatFunc F)
variable {s t : RatFunc F} {G : ℕ → RatFunc F} {M B : ℕ → F}
open SigmaRail (hub translate)
variable {d i : ℕ}
open SigmaQuay (send send_poly)
variable {K : Type} [Field K] [Algebra F K] {Q A : ℕ → K}

lemma initial [CharZero F] (c : Path G M B Q A) (s : Stable G M B d) (g : 0< d) :
    (G 0).num.natDegree≤ d := by
  by_contra! h
  obtain ⟨e,w,k,z⟩ := invariant c s g h
  obtain ⟨_,⟨j,rfl⟩,u⟩ := infinite_label c.finite
  have a := advance c.toCharts s h j
  have b : (G j).num.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0<(G j).num.natDegree))
  have y := finite_power (r:=w) ((map_ne_zero (algebraMap F K)).mpr b) k
  apply u
  apply (c.distinct (G j) y).subset
  intro i t
  change G i=G j at t
  have l := z i
  rw [t] at l
  exact l

lemma Stable.later (s : Stable G M B d) (n : ℕ) :
    Stable (fun i => G (n+i)) (fun i => M (n+i)) (fun i => B (n+i)) d := by
  refine ⟨fun i => s.1 _,?_⟩
  intro i
  simp only [←add_assoc]
  exact s.2 _

theorem bounded [CharZero F] (c : Path G M B Q A) (s : Stable G M B d)
    (g : 0< d) (i : ℕ) : (G i).num.natDegree≤ d := by
  simpa only [add_zero] using initial (c.later i) (s.later i) g

#print axioms initial
#print axioms Stable.later
#print axioms bounded
end
end SigmaDock

/-! Track the coefficient at a chosen degree even when the polynomial has smaller degree. -/

namespace SigmaDock
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaRail (line line_ne comp_ne degree length main root_count phi phi_ne no_roots
  shift shifted gain offset Charts constant scaled)
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}
local notation "inc" => algebraMap F[X] (RatFunc F)
variable {s t : RatFunc F} {G : ℕ → RatFunc F} {M B : ℕ → F}
open SigmaRail (hub translate)
variable {d i : ℕ}

lemma line_coeff (h : m≠0) (b : F) (w : p.natDegree≤ d) :
    (p.comp (line m b)).coeff d=p.coeff d*m^d := by
  rcases w.eq_or_lt with u|u
  · subst d
    have k := coeff_comp_degree_mul_degree (p:=p) (q:=line m b) (by rw [degree h];decide)
    rwa [degree h,mul_one,SigmaRail.top h,←coeff_natDegree] at k
  rw [coeff_eq_zero_of_natDegree_lt (by rwa [length h]),coeff_eq_zero_of_natDegree_lt u,zero_mul]

lemma square_coeff (h : m≠0) (b : F) (w : p.natDegree≤ d) :
    (p.comp (line m b)*line m b^2).coeff (d+2)=p.coeff d*m^(d+2) := by
  have g : (p*X^2).natDegree≤ d+2 :=
    natDegree_mul_le.trans (Nat.add_le_add w (natDegree_X_pow _).le)
  have z := line_coeff h b g
  rwa [mul_comp,pow_comp,X_comp,coeff_mul_X_pow] at z

lemma transfer_coeff (w : s.num.natDegree≤ d) (h : s.denom.natDegree=d) :
    (transfer s).coeff (d+2)=s.num.coeff d+1 := by
  have a : (s.num+s.denom).natDegree≤ d := (natDegree_add_le _ _).trans (max_le w h.le)
  have g : ((s.num+s.denom)*(X+1)).natDegree< d+2 := by
    apply lt_of_le_of_lt natDegree_mul_le
    rw [←C_1,natDegree_X_add_C]
    omega
  have k : s.denom.coeff d=1 := by
    rw [←h,coeff_natDegree,(RatFunc.monic_denom s).leadingCoeff]
  rw [transfer,phi,add_assoc (X^2),mul_add,coeff_sub,coeff_add,
    coeff_eq_zero_of_natDegree_lt g,coeff_eq_zero_of_natDegree_lt (p:=s.denom) (by omega),
    add_zero,sub_zero,coeff_mul_X_pow,coeff_add,k]

#print axioms line_coeff
#print axioms square_coeff
#print axioms transfer_coeff
end
end SigmaDock

/-! A proper fraction transports its coefficient at infinity and its numerator at the pole by two scalar equations. -/

namespace SigmaDock
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaRail (line line_ne comp_ne degree length main root_count phi phi_ne no_roots
  shift shifted gain offset Charts constant scaled)
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}
local notation "inc" => algebraMap F[X] (RatFunc F)
variable {s t : RatFunc F} {G : ℕ → RatFunc F} {M B : ℕ → F}
open SigmaRail (hub translate)
variable {d i : ℕ}
open SigmaQuay (send send_poly)
variable {K : Type} [Field K] [Algebra F K] {Q A : ℕ → K}

def center (s : RatFunc F) := hub s.denom
def residue (s : RatFunc F) := s.num.eval (center s)
def upper (d : ℕ) (s : RatFunc F) := s.num.coeff d

variable [CharZero F]

lemma residue_ne (c : Path G M B Q A) (s : Stable G M B d) (g : 0< d) (i : ℕ) :
    residue (G i)≠0 := by
  apply separate (RatFunc.isCoprime_num_denom _)
  rw [single c s g,eval_pow,eval_sub,eval_C,eval_X,center,sub_self,zero_pow g.ne']

lemma lower_step (c : Path G M B Q A) (s : Stable G M B d) (g : 0< d) (i : ℕ) :
    residue (G (i+1))*center (G (i+1))^2=
      M i^d*residue (G i)*(phi F).eval (center (G i)) := by
  have z : (G i).denom.eval (center (G i))=0 := by
    rw [single c s g,eval_pow,eval_sub,eval_C,eval_X,center,sub_self,zero_pow g.ne']
  have k : (line (M i) (B i)).eval (center (G i))=center (G (i+1)) := by
    rw [line,eval_add,eval_mul,eval_C,eval_X,eval_C,center,center,centers c.toCharts s g]
  have w := congrArg (eval (center (G i))) (update c.toCharts s i)
  rw [eval_mul,eval_comp,eval_pow,k,eval_mul,eval_C,transfer,eval_sub,eval_mul,eval_add,
    z,add_zero,sub_zero,←mul_assoc] at w
  exact w

lemma upper_step (c : Path G M B Q A) (s : Stable G M B d) (g : 0< d) (i : ℕ) :
    upper d (G (i+1))*M i^2=upper d (G i)+1 := by
  have w := congrArg (fun p : F[X] => p.coeff (d+2)) (update c.toCharts s i)
  rw [square_coeff (c.nz _) _ (bounded c s g _),coeff_C_mul,
    transfer_coeff (bounded c s g _) (s.1 _),pow_add,mul_left_comm] at w
  exact mul_left_cancel₀ (pow_ne_zero _ (c.nz i)) w

#print axioms residue_ne
#print axioms lower_step
#print axioms upper_step
end
end SigmaDock

/-! Neither coordinate of a specialized proper fraction is a coefficient-field element. -/

namespace SigmaDock
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaRail (line line_ne comp_ne degree length main root_count phi phi_ne no_roots
  shift shifted gain offset Charts constant scaled)
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}
local notation "inc" => algebraMap F[X] (RatFunc F)
variable {s t : RatFunc F} {G : ℕ → RatFunc F} {M B : ℕ → F}
open SigmaRail (hub translate)
variable {d i : ℕ}
open SigmaQuay (send send_poly)
variable {K : Type} [Field K] [Algebra F K] {Q A : ℕ → K}

lemma not_constant (c : Path G M B Q A) (i : ℕ) (r : F) : Q i≠algebraMap F K r := by
  intro h
  exact c.free _ ⟨X-C r,X_sub_C_ne_zero _,by rw [map_sub,aeval_X,aeval_C,h,sub_self]⟩

lemma outside [CharZero F] (c : Path G M B Q A) (s : Stable G M B d)
    (g : 0< d) (i : ℕ) (r : F) : A i≠algebraMap F K r := by
  intro h
  have w : (G i).num=C r*(G i).denom := by
    apply transcendental_iff_injective.mp (c.free i)
    rw [c.evaluate,h,map_mul,aeval_C]
  apply residue_ne c s g i
  rw [residue,w,eval_mul,single c s g,eval_pow,eval_sub,eval_C,eval_X,eval_C,center,
    sub_self,zero_pow g.ne',mul_zero]

def shifted (s : RatFunc F) := s.num.comp (line 1 (center s))

lemma shifted_bound [CharZero F] (c : Path G M B Q A) (s : Stable G M B d)
    (g : 0< d) (i : ℕ) :
    (shifted (G i)).natDegree≤ d ∧ (shifted (G i)).coeff d=upper d (G i) ∧
    aeval (delta (G i) (Q i)) (shifted (G i))=A i * delta (G i) (Q i)^d := by
  rw [shifted,length one_ne_zero,line_coeff one_ne_zero _ (bounded c s g i),
    one_pow,mul_one,aeval_comp]
  have e : aeval (delta (G i) (Q i)) (line 1 (center (G i)))=Q i := by
    rw [line,map_add,map_mul,aeval_X,aeval_C,aeval_C,map_one,one_mul,delta,center,sub_add_cancel]
  rw [e,c.evaluate,single c s g,map_pow,map_sub,aeval_X,aeval_C]
  exact ⟨bounded c s g i,rfl,rfl⟩

#print axioms not_constant
#print axioms outside
#print axioms shifted_bound
end
end SigmaDock
