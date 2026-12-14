import SigmaPolyGraphAll
import SigmaAtlasAll

/-! A repeated polynomial factor specializes to the next square base times a divisor of the common denominator. The cofactor need only be prime, possibly equal to that base. -/

namespace SigmaContinuation
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaPolyGraph

variable {F G H : ℤ[X]} {P Q R : ℚ[X]}
variable {M N B n d k h i j q r a b t u v : ℕ}
variable {S T U : Finset ℕ} {x y : ℤ}

lemma remove_prime (p : b.Prime) (e : u^2 ∣ d*b) : u ∣ d := by
  by_cases a : b ∣ u
  · have h : u*b ∣ d*b := (Nat.mul_dvd_mul_left u a).trans (by simpa [sq] using e)
    exact Nat.dvd_of_mul_dvd_mul_right p.pos h
  have c := (p.coprime_iff_not_dvd.mpr a).symm
  exact c.dvd_of_dvd_mul_right ((dvd_pow_self u (by decide : 2≠0)).trans e)

lemma quotient (p : b.Prime) (g : 0< r) (e : u^2 ∣ d*b*r^2) (m : r ∣ u) :
    ∃ v : ℕ,v ∣ d ∧ u=v*r := by
  obtain ⟨v,w⟩ := m
  rw [w,mul_comm r,mul_pow] at e
  exact ⟨v,remove_prime p (Nat.dvd_of_mul_dvd_mul_right (pow_pos g 2) e),w.trans (mul_comm _ _)⟩

lemma repeated (p : b.Prime) (g : 0< r) (a : G^2 ∣ F)
    (e : (F.eval (t:ℤ)).natAbs=d*b*r^2)
    (m : r ∣ (G.eval (t:ℤ)).natAbs) :
    ∃ v : ℕ,v ∣ d ∧ (G.eval (t:ℤ)).natAbs=v*r := by
  apply quotient p g _ m
  rw [←e]
  obtain ⟨H,z⟩ := a
  rw [z,eval_mul,eval_pow,Int.natAbs_mul,Int.natAbs_pow]
  exact dvd_mul_right _ _

#print axioms remove_prime
#print axioms quotient
#print axioms repeated
end
end SigmaContinuation

/-! Positive-degree irreducible divisors are enough as long as the value prime does not divide the leading coefficient. -/

namespace SigmaContinuation
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaPolyGraph

variable {F G H : ℤ[X]} {P Q R : ℚ[X]}
variable {M N B n d k h i j q r a b t u v : ℕ}
variable {S T U : Finset ℕ} {x y : ℤ}

lemma factors (F : ℤ[X]) (p : F≠0) :
    ∃ U : Finset ℤ[X],U.card≤ F.natDegree ∧
      (∀ G∈U,Irreducible G ∧ G∣F ∧ 0< G.natDegree) ∧
      ∀ t r : ℕ, r.Prime → ¬r∣F.leadingCoeff.natAbs → r∣(F.eval (t:ℤ)).natAbs →
        ∃ G∈U,r∣(G.eval (t:ℤ)).natAbs := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (p rfl).elim
  | unit F u =>
    refine ⟨∅,by simp,by simp,?_⟩
    intro t r a _ v
    obtain ⟨G,g,z,_⟩ := pick F a p v
    exact (g.not_isUnit (isUnit_of_dvd_unit z u)).elim
  | mul V W v w ih =>
    obtain ⟨T,c,h,k⟩ := ih v
    have b (G : ℤ[X]) (j : G∈T) : Irreducible G ∧ G∣W*V ∧ 0< G.natDegree := by
      obtain ⟨i,a,d⟩ := h G j
      exact ⟨i,a.trans (dvd_mul_left _ _),d⟩
    rw [natDegree_mul w.ne_zero v,leadingCoeff_mul,Int.natAbs_mul]
    rcases Nat.eq_zero_or_pos W.natDegree with e|e
    · refine ⟨T,by omega,b,?_⟩
      intro t r a l z
      rw [eval_mul,Int.natAbs_mul] at z
      rcases a.dvd_mul.mp z with y|y
      · have o : W.eval (t:ℤ)=W.leadingCoeff := by
          rw [eq_C_of_natDegree_eq_zero e,eval_C,leadingCoeff_C]
        rw [o] at y
        exact (l (dvd_mul_of_dvd_left y _)).elim
      exact k t r a (fun i => l (dvd_mul_of_dvd_right i _)) y
    refine ⟨insert W T,(card_insert_le ..).trans (by omega),?_,?_⟩
    · intro G d
      rcases mem_insert.mp d with rfl|j
      · exact ⟨w,dvd_mul_right _ _,e⟩
      exact b G j
    intro t r a l z
    rw [eval_mul,Int.natAbs_mul] at z
    rcases a.dvd_mul.mp z with y|y
    · exact ⟨W,mem_insert_self ..,y⟩
    obtain ⟨G,i,o⟩ := k t r a (fun j => l (dvd_mul_of_dvd_right j _)) y
    exact ⟨G,mem_insert_of_mem i,o⟩

#print axioms factors
end
end SigmaContinuation

/-! Small values at more than d samples give a common coefficient bound for every integer factor. Only a bounded set of primes can occur on two coprime factors at once. -/

namespace SigmaContinuation
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaPolyGraph

variable {F G H : ℤ[X]} {P Q R : ℚ[X]}
variable {M N B n d k h i j q r a b t u v : ℕ}
variable {S T U : Finset ℕ} {x y : ℤ}

def Pack (N d k : ℕ) (F : ℤ[X]) (S : Finset ℕ) :=
  F.natDegree≤ d ∧ d< S.card ∧ ∀ t∈S,t≤ N^2 ∧ (F.eval (t:ℤ)).natAbs≠0 ∧
    (F.eval (t:ℤ)).natAbs≤ N^k

lemma Pack.ne (e : Pack N d k F S) : F≠0 := by
  obtain ⟨i,j⟩ := card_pos.mp (Nat.zero_lt_of_lt e.2.1)
  intro b
  exact (e.2.2 i j).2.1 (by simp [b])

lemma Pack.factor (e : Pack N d k F S) (n : 2≤ N) (w : G∣F) :
    G.natDegree≤ d ∧ Small (N^(k+5*d)) G := by
  have u := (natDegree_le_of_dvd w e.ne).trans e.1
  refine ⟨u,interpolate d n e.2.1 u ?_⟩
  intro t j
  obtain ⟨a,b,c⟩ := e.2.2 _ j
  exact ⟨a,(Nat.le_of_dvd (Nat.pos_of_ne_zero b)
    (Int.natAbs_dvd_natAbs.mpr (eval_dvd w))).trans c⟩

def budget (d k : ℕ) := (k+5*d+1)*3^(d+d)

lemma Pack.split (e : Pack N d k F S) (n : 2≤ N) (w : F=G*H)
    (p : Irreducible G) (m : ¬G∣H) :
    ∃ z : ℤ,z≠0 ∧ z.natAbs≤ N^budget d k ∧ Captures G H z := by
  have b : G∣F := ⟨H,w⟩
  have c : H∣F := w ▸ dvd_mul_left _ _
  have i : Separate G H := fun J u v l => (m ((u.dvd_symm p v).trans l)).elim
  obtain ⟨s,a⟩ := e.factor n b
  obtain ⟨t,f⟩ := e.factor n c
  have y : 2≤ N^(k+5*d+1) := n.trans (Nat.le_self_pow (by omega) _)
  have l : N^(k+5*d)≤ N^(k+5*d+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h : H≠0 := fun j => m (by simp [j])
  obtain ⟨z,j,o,r⟩ := eliminate (d+d) y (a.up l) (f.up l) p.ne_zero h i (by omega)
  exact ⟨z,j,by rwa [budget,pow_mul],r⟩

#print axioms Pack.ne
#print axioms Pack.factor
#print axioms Pack.split
end
end SigmaContinuation

/-! For any simple factor, the possible prime bases either lie on a bounded list or give a nonsingular square divisor on that one factor. -/

namespace SigmaContinuation
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaPolyGraph

variable {F G H : ℤ[X]} {P Q R : ℚ[X]}
variable {M N B n d k h i j q r a b t u v : ℕ}
variable {S T U : Finset ℕ} {x y : ℤ}

def large (N : ℕ) (x : ℤ) := x.natAbs.primeFactors.filter (N < ·)

lemma in_large (nz : x≠0) (p : r.Prime) (l : N< r) (c : r ∣ x.natAbs) :
    r∈large N x :=
  mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨p,c,Int.natAbs_ne_zero.mpr nz⟩,l⟩

lemma common (nz : x≠0) (p : r.Prime) (l : N< r) (w : Captures G H x)
    (c : r ∣ (G.eval (t:ℤ)).natAbs) (o : r ∣ (H.eval (t:ℤ)).natAbs) : r∈large N x :=
  in_large nz p l (Int.natCast_dvd.mp (w _ _ (Int.natCast_dvd.mpr c) (Int.natCast_dvd.mpr o)))

def Clean (d N : ℕ) (G : ℤ[X]) (t : ℕ) :=
  SigmaSieve.simple (template d) (params d G) N t

lemma Pack.once (e : Pack N d k F S) (n : 2≤ N) (m : d≤ N)
    (w : G∣F) (p : Irreducible G) (o : 0< G.natDegree) (a : ¬G^2∣F) :
    ∃ V : Finset ℕ,V.card≤2*budget d k ∧
    ∀ t∈S,∀ r : ℕ,r.Prime → N< r → r^2∣(F.eval (t:ℤ)).natAbs →
      r∣(G.eval (t:ℤ)).natAbs → r∈V ∨ Clean d N G t := by
  obtain ⟨l,y⟩ := e.factor n w
  obtain ⟨H,z⟩ := w
  have i : ¬G∣H := fun j => a (by rw [sq,z];exact mul_dvd_mul_left _ j)
  obtain ⟨x,j,b,c⟩ := e.split n z p i
  obtain ⟨v,s,h,u⟩ := discriminant n m y p o l
  refine ⟨large N x ∪ large N v,?_,?_⟩
  · have j1 : (large N x).card≤ budget d k := SigmaSkew.large_factors n (Int.natAbs_pos.mpr j) b
    have j2 : (large N v).card≤ budget d k := SigmaSkew.large_factors n (Int.natAbs_pos.mpr s) h
    exact (card_union_le _ _).trans (by omega)
  intro t ht r pr lr hr gr
  refine or_iff_not_imp_left.mpr ?_
  intro z'
  have d' : ¬r ∣ (H.eval (t:ℤ)).natAbs :=
    fun a' => z' (mem_union_left _ (common j pr lr c gr a'))
  have m' : ¬r ∣ ((derivative G).eval (t:ℤ)).natAbs :=
    fun a' => z' (mem_union_right _ (common s pr lr u gr a'))
  rw [z,eval_mul,Int.natAbs_mul] at hr
  have g : G.eval (t:ℤ)≠0 := by
    intro a'
    exact (e.2.2 _ ht).2.1 (by simp [z,a'])
  unfold Clean SigmaSieve.simple
  rw [(decode l t).1,(decode l t).2]
  exact ⟨g,r,pr,lr,((pr.coprime_iff_not_dvd.mpr d').pow_left 2).dvd_of_dvd_mul_right hr,m'⟩

#print axioms in_large
#print axioms common
#print axioms Pack.once
end
end SigmaContinuation

/-! One list of large primes and one set of nonsingular input tests suffice for all the factorizations of the sampled values. -/

namespace SigmaContinuation
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaPolyGraph

variable {F G H : ℤ[X]} {P Q R : ℚ[X]}
variable {M N B n d k h i j q r a b t u v : ℕ}
variable {S T U : Finset ℕ} {x y : ℤ}

def charge (d k : ℕ) := k+5*d+d*(2*budget d k)

lemma Pack.cases (e : Pack N d k F S) (n : 2≤ N) (m : d≤ N) :
    ∃ A : Finset ℤ[X], ∃ V : Finset ℕ,A.card≤ d ∧ V.card≤ charge d k ∧
    (∀ G∈A,G∣F ∧ 0< G.natDegree) ∧
    ∀ t∈S,∀ r : ℕ,r.Prime → N< r → r^2∣(F.eval (t:ℤ)).natAbs →
      r∈V ∨ ∃ G∈A,Clean d N G t ∨ (G^2∣F ∧ r∣(G.eval (t:ℤ)).natAbs) := by
  obtain ⟨A,y,o,w⟩ := factors F e.ne
  choose! V a v using fun G f h => e.once n m (o G f).2.1 (o G f).1 (o G f).2.2 h
  let W := A.filter (fun G => ¬G^2∣F)
  have c := y.trans e.1
  let D := large N F.leadingCoeff
  have b := leadingCoeff_ne_zero.mpr e.ne
  have j : D.card≤ k+5*d := SigmaSkew.large_factors n (Int.natAbs_pos.mpr b)
    (e.factor n (dvd_refl F)).2.lead
  refine ⟨A,D ∪ W.biUnion V,c,?_,fun G f => (o G f).2,?_⟩
  · have z : W.card≤ d := (card_filter_le _ _).trans c
    apply (card_union_le _ _).trans
    apply Nat.add_le_add j
    apply le_trans _ (Nat.mul_le_mul_right _ z)
    apply card_biUnion_le_card_mul
    intro G l
    obtain ⟨i,f⟩ := mem_filter.mp l
    exact a G i f
  intro t ht r p l u
  by_cases h : r∣F.leadingCoeff.natAbs
  · exact .inl (mem_union_left _ (in_large b p l h))
  obtain ⟨G,f,g⟩ := w t r p h ((dvd_pow_self r (by decide : 2≠0)).trans u)
  by_cases s : G^2∣F
  · exact .inr ⟨G,f,.inr ⟨s,g⟩⟩
  rcases v G f s t ht r p l u g with i|i
  · exact .inl (mem_union_right _ (mem_biUnion.mpr ⟨G,mem_filter.mpr ⟨f,s⟩,i⟩))
  exact .inr ⟨G,f,.inl i⟩

#print axioms Pack.cases
end
end SigmaContinuation

/-! The polynomial sieve is applied after all coefficient bounds are obtained from sample values alone. The union over simple factors still costs a subpower of inputs. -/

namespace SigmaContinuation
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaPolyGraph

variable {F G H : ℤ[X]} {P Q R : ℚ[X]}
variable {M N B n d k h i j q r a b t u v : ℕ}
variable {S T U : Finset ℕ} {x y : ℤ}

def inWindow (N u : ℕ) (S : Finset ℕ) := ∀ t∈S,u≤ t ∧ t≤ u+N ∧ 0< t

def cutSet (N d : ℕ) (S : Finset ℕ) (A : Finset ℤ[X]) :=
  A.biUnion (fun G => S.filter (Clean d N G))

theorem windows (d k h : ℕ) (l : 0< h) :
    ∀ᶠ N : ℕ in atTop,∀ F S, Pack N d k F S → ∀ u,inWindow N u S →
    ∀ A : Finset ℤ[X],A.card≤ d → (∀ G∈A,G∣F ∧ 0< G.natDegree) →
    (cutSet N d S A).card^h≤ N := by
  obtain ⟨L,v⟩ := SigmaSieve.sieve (template d) (k+5*d+2) (2*h) (by omega)
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop (d^(2*h)),
    eventually_ge_atTop 2] with N b c n
  intro F S e u w A a f
  apply total (fun G => S.filter (Clean d N G)) l ((Nat.pow_le_pow_left a _).trans c)
    (Subset.refl _)
  intro G i
  obtain ⟨_,z⟩ := e.factor n (f G i).1
  obtain ⟨g,t⟩ := param_bounds d n z
  refine v N b (params d G) g (fun j => (t j).trans (Nat.pow_le_pow_right
    (by omega) (by omega))) u _ ?_
  intro q j
  obtain ⟨m,o⟩ := mem_filter.mp j
  obtain ⟨y,x,p⟩ := w q m
  exact ⟨y,x,p,(e.2.2 q m).1.trans (Nat.pow_le_pow_right (by omega) (by omega)),o⟩

#print axioms windows
end
end SigmaContinuation

/-! Multiplying the divided difference by the product of sample distances restores integrality at every retained node. -/

namespace SigmaContinuation
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaPolyGraph

variable {F G H : ℤ[X]} {P Q R : ℚ[X]}
variable {M N B n d k h i j q r a b t u v : ℕ}
variable {S T U : Finset ℕ} {x y : ℤ}

def IntegralAt (P : ℚ[X]) (q : ℕ) := ∃ v : ℤ,P.eval (q:ℚ)=(v:ℚ)

def gaps (q : ℕ) (S : Finset ℕ) := ∏ t∈S,((t:ℤ)-q).natAbs

lemma size_gaps (a : q∉S) (l : q≤ N^2) (o : ∀ t∈S,t≤ N^2) :
    0< gaps q S ∧ gaps q S≤ N^(2*S.card) := by
  unfold gaps
  constructor
  · apply prod_pos
    intro t h
    have : t≠q := fun e => a (e ▸ h)
    omega
  rw [pow_mul,← prod_const]
  exact prod_le_prod (fun i e => by have := o i e;omega)

lemma gaps_dvd (j : t∈S) (q : ℕ) : ((t:ℤ)-q) ∣ (gaps q S:ℤ) := by
  rw [← Int.natAbs_dvd]
  exact Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem (fun t : ℕ => ((t:ℤ)-q).natAbs) j)

lemma divided (e : P-C (x:ℚ)=(X-C (q:ℚ))*Q)
    (t : ℕ) (j : t∈S) (a : IntegralAt P t) :
    IntegralAt (C ((gaps q S):ℚ)*Q) t := by
  obtain ⟨v,y⟩ := a
  have z := congrArg (eval (t:ℚ)) e
  simp only [eval_sub,y,eval_C,eval_mul,eval_X] at z
  obtain ⟨w,g⟩ := gaps_dvd j q
  have c : (gaps q S:ℚ)=((t:ℚ)-q)*w := by exact_mod_cast g
  refine ⟨w*(v-x),?_⟩
  rw [eval_mul,eval_C,c]
  push_cast
  rw [z]
  ring

#print axioms size_gaps
#print axioms gaps_dvd
#print axioms divided
end
end SigmaContinuation

/-! Integer values at any d+1 nodes of size at most N squared suffice to clear all denominators with a multiplier bounded by N to the d(d+1). -/

namespace SigmaContinuation
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaPolyGraph

variable {F G H : ℤ[X]} {P Q R : ℚ[X]}
variable {M N B n d k h i j q r a b t u v : ℕ}
variable {S T U : Finset ℕ} {x y : ℤ}

open SigmaAtlas (Clears)

lemma prepend (e : P-C (x:ℚ)=(X-C (q:ℚ))*Q) (z : Clears (C (v:ℚ)*Q) u F) :
    Clears P (u*v) (C ((u:ℤ)*v*x)+(X-C (q:ℤ))*F) := by
  unfold Clears
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,map_C,z]
  simp only [Int.coe_castRingHom,Int.cast_natCast,Nat.cast_mul,map_mul]
  rw [show P=C (x:ℚ)+(X-C (q:ℚ))*Q by linear_combination e]
  ring

theorem denominator (d : ℕ) (w : P.natDegree≤ d) (l : d< S.card)
    (a : ∀ t∈S,t≤ N^2 ∧ IntegralAt P t) :
    ∃ v : ℕ,0< v ∧ v≤ N^(d*(d+1)) ∧ ∃ F,Clears P v F := by
  induction d generalizing P S with
  | zero =>
    obtain ⟨q,i⟩ := card_pos.mp l
    obtain ⟨x,e⟩ := (a q i).2
    have j := eq_C_of_natDegree_le_zero w
    rw [j,eval_C] at e
    refine ⟨1,by decide,by simp,C x,?_⟩
    simp [Clears,show P=C (x:ℚ) from j.trans (congrArg C e)]
  | succ d ih =>
    obtain ⟨q,i⟩ := card_pos.mp (Nat.zero_lt_of_lt l)
    obtain ⟨x,u⟩ := (a q i).2
    obtain ⟨Q,e⟩ := X_sub_C_dvd_sub_C_eval (p:=P) (a:=(q:ℚ))
    rw [u] at e
    have z : Q.natDegree≤ d := by
      by_cases h : Q=0
      · simp [h]
      have b := natDegree_sub_le P (C (x:ℚ))
      rw [e,natDegree_mul (X_sub_C_ne_zero _) h,natDegree_X_sub_C,natDegree_C] at b
      omega
    obtain ⟨T,y,c⟩ := exists_subset_card_eq (show d+1≤(S.erase q).card by
      rw [card_erase_of_mem i];omega)
    have g : T⊆S := y.trans (erase_subset _ _)
    obtain ⟨m,f⟩ := size_gaps (fun h => notMem_erase q S (y h)) (a q i).1
      (fun t j => (a t (g j)).1)
    obtain ⟨v,p,b,F,h⟩ := ih ((natDegree_C_mul_le (gaps q T:ℚ) Q).trans z)
      (show d< T.card by omega)
      (fun t j => ⟨(a t (g j)).1,divided e t j (a t (g j)).2⟩)
    refine ⟨v*gaps q T,Nat.mul_pos p m,?_,_,prepend e h⟩
    rw [c] at f
    exact (Nat.mul_le_mul b f).trans_eq (by rw [←pow_add];congr 1;ring)

#print axioms prepend
#print axioms denominator
end
end SigmaContinuation

/-! Normalize a rational polynomial using the sampled integral values. This introduces no external height assumption, including on its denominator. -/

namespace SigmaContinuation
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaPolyGraph

variable {F G H : ℤ[X]} {P Q R : ℚ[X]}
variable {M N B n d k h i j q r a b t u v : ℕ}
variable {S T U : Finset ℕ} {x y : ℤ}
open SigmaAtlas (Clears)
variable {A : Finset ℤ[X]} {V E : Finset ℕ} {W : Finset ℚ[X]}

structure Sample (N : ℕ) (P : ℚ[X]) (t r b : ℕ) : Prop where
  prime : r.Prime
  other : b.Prime
  large : N< r
  value : P.eval (t:ℚ)=(b:ℚ)*r^2
  size : b*r^2≤ N^5

lemma Sample.integral (h : Sample N P t r b) : IntegralAt P t :=
  ⟨(b:ℤ)*r^2,by rw [h.value];norm_cast⟩

lemma cast_eval (F : ℤ[X]) (t : ℕ) :
    (F.map (Int.castRingHom ℚ)).eval (t:ℚ)=((F.eval (t:ℤ):ℤ):ℚ) := by
  simp

lemma Sample.scale (h : Sample N P t r b) (e : Clears P v F) :
    (F.eval (t:ℤ)).natAbs=v*b*r^2 := by
  have w : F.eval (t:ℤ)=(v:ℤ)*b*r^2 := by
    apply Int.cast_injective (α:=ℚ)
    rw [←cast_eval,e,eval_mul,eval_C,h.value]
    push_cast
    ring
  rw [w]
  simp [Int.natAbs_mul,Int.natAbs_pow]

def Samples (N d : ℕ) (P : ℚ[X]) (S : Finset ℕ) :=
  P.natDegree≤ d ∧ ∀ t∈S,t≤ N^2 ∧ ∃ r b,Sample N P t r b

def power (d : ℕ) := d*(d+1)+5

lemma Samples.normalize (w : Samples N d P S) (e : d< S.card) :
    ∃ v : ℕ,0< v ∧ v≤ N^(d*(d+1)) ∧
    ∃ F,Clears P v F ∧ Pack N d (power d) F S := by
  obtain ⟨v,h,g,F,p⟩ := denominator d w.1 e (by
    intro t j
    obtain ⟨a,r,b,k⟩ := w.2 t j
    exact ⟨a,k.integral⟩)
  refine ⟨v,h,g,F,p,?_,e,?_⟩
  · rw [←natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) (by exact Int.cast_injective) F,p]
    exact (natDegree_C_mul_le _ _).trans w.1
  intro t j
  obtain ⟨a,r,b,k⟩ := w.2 t j
  rw [k.scale p,mul_assoc,power,pow_add]
  exact ⟨a,mul_ne_zero h.ne' (mul_ne_zero k.other.ne_zero (pow_ne_zero _ k.prime.ne_zero)),
    Nat.mul_le_mul g k.size⟩

#print axioms Sample.integral
#print axioms cast_eval
#print axioms Sample.scale
#print axioms Samples.normalize
end
end SigmaContinuation

/-! Every repeated factor gives signed rational polynomials for the next base. Each is a square divisor of the original rational polynomial. -/

namespace SigmaContinuation
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaPolyGraph

variable {F G H : ℤ[X]} {P Q R : ℚ[X]}
variable {M N B n d k h i j q r a b t u v : ℕ}
variable {S T U : Finset ℕ} {x y : ℤ}
open SigmaAtlas (Clears)
variable {A : Finset ℤ[X]} {V E : Finset ℕ} {W : Finset ℚ[X]}

def scaled (G : ℤ[X]) (x : ℤ) := C (x:ℚ)⁻¹ * G.map (Int.castRingHom ℚ)

lemma lift (c : Clears P v F) (h : 0< v) (e : G^2∣F) (a : x≠0) :
    scaled G x ^ 2 ∣ P := by
  obtain ⟨H,y⟩ := e
  have z : (v:ℚ) ≠ 0 := by exact_mod_cast h.ne'
  have k : (x:ℚ) ≠ 0 := by exact_mod_cast a
  refine ⟨C (v:ℚ)⁻¹ * C (x:ℚ)^2 * H.map (Int.castRingHom ℚ),?_⟩
  have b : C (x:ℚ)⁻¹ * C (x:ℚ) = 1 := by rw [←map_mul,inv_mul_cancel₀ k,map_one]
  apply mul_left_cancel₀ (show C (v:ℚ)≠0 from C_ne_zero.mpr z)
  rw [←c,y,Polynomial.map_mul,Polynomial.map_pow,scaled]
  have j : C (v:ℚ)*C (v:ℚ)⁻¹=1 := by rw [←map_mul,mul_inv_cancel₀ z,map_one]
  conv_lhs =>
    rw [←one_mul ((G.map (Int.castRingHom ℚ))^2 * _),←j,
      ←one_mul ((G.map (Int.castRingHom ℚ))^2 * _),←one_pow (n:=2) (M:=ℚ[X]),←b]
  ring

lemma scale_eval (e : G.eval (t:ℤ)=x*r) (a : x≠0) :
    (scaled G x).eval (t:ℚ)=(r:ℚ) := by
  rw [scaled,eval_mul,eval_C,cast_eval,e]
  push_cast
  rw [←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast a),one_mul]

lemma sign (g : 0< v) (e : (G.eval (t:ℤ)).natAbs=v*r) :
    ∃ x : ℤ,(x=v ∨ x=-(v:ℤ)) ∧ x≠0 ∧ G.eval (t:ℤ)=x*r := by
  rcases le_total 0 (G.eval (t:ℤ)) with h|h
  · exact ⟨v,.inl rfl,by omega,by rw [←Int.natAbs_of_nonneg h,e];norm_cast⟩
  refine ⟨-(v:ℤ),.inr rfl,by omega,?_⟩
  have p := Int.natAbs_of_nonneg (neg_nonneg.mpr h)
  rw [Int.natAbs_neg,e] at p
  push_cast at p
  linarith

#print axioms lift
#print axioms scale_eval
#print axioms sign
end
end SigmaContinuation

/-! Combine the primes on the resultant and discriminant lists with the signed rescalings of irreducible factors. The resulting polynomials have a uniform count. -/

namespace SigmaContinuation
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaPolyGraph

variable {F G H : ℤ[X]} {P Q R : ℚ[X]}
variable {M N B n d k h i j q r a b t u v : ℕ}
variable {S T U : Finset ℕ} {x y : ℤ}
open SigmaAtlas (Clears)
variable {A : Finset ℤ[X]} {V E : Finset ℕ} {W : Finset ℚ[X]}

def choices (A : Finset ℤ[X]) (V : Finset ℕ) (v : ℕ) :=
  V.image (fun r : ℕ => C (r:ℚ)) ∪
    ((A ×ˢ v.divisors).image (fun z => scaled z.1 (z.2:ℤ)) ∪
     (A ×ˢ v.divisors).image (fun z => scaled z.1 (-(z.2:ℤ))))

lemma choices_size (a : A.card≤ d) (c : V.card≤ k) (v : ℕ) :
    (choices A V v).card≤ k+2*d*v.divisors.card := by
  have j : (A ×ˢ v.divisors).card≤ d*v.divisors.card := by
    rw [card_product]
    exact Nat.mul_le_mul_right _ a
  unfold choices
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (card_image_le.trans c)
  rw [mul_assoc,two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans j) (card_image_le.trans j))

def Branch (P : ℚ[X]) (W : Finset ℚ[X]) (t r : ℕ) :=
  ∃ R∈W,R^2∣P ∧ R.eval (t:ℚ)=(r:ℚ)

lemma fixed_branch (p : 0< r) (m : r∈V) : Branch P (choices A V v) t r := by
  refine ⟨C (r:ℚ),mem_union_left _ (mem_image.mpr ⟨r,m,rfl⟩),?_,eval_C⟩
  have e : (r:ℚ)≠0 := by exact_mod_cast p.ne'
  exact ((isUnit_iff_ne_zero.mpr e).map C).pow 2 |>.dvd

lemma sampled_branch (z : Sample N P t r b) (e : Clears P v F)
    (h : 0< v) (i : G∈A) (w : G^2∣F) (a : r∣(G.eval (t:ℤ)).natAbs) :
    Branch P (choices A V v) t r := by
  obtain ⟨u,j,l⟩ := repeated z.other z.prime.pos w (z.scale e) a
  obtain ⟨x,p,m,d⟩ := sign (Nat.pos_of_dvd_of_pos j h) l
  refine ⟨scaled G x,mem_union_right _ ?_,lift e h w m,scale_eval d m⟩
  have k : (G,u)∈A ×ˢ v.divisors := mem_product.mpr ⟨i,Nat.mem_divisors.mpr ⟨j,h.ne'⟩⟩
  rcases p with rfl|rfl
  · exact mem_union_left _ (mem_image.mpr ⟨(G,u),k,rfl⟩)
  exact mem_union_right _ (mem_image.mpr ⟨(G,u),k,rfl⟩)

#print axioms choices_size
#print axioms fixed_branch
#print axioms sampled_branch
end
end SigmaContinuation

/-! Bounded sums and products of divisors of polynomially bounded numbers remain smaller than any fixed positive power of the scale. -/

namespace SigmaContinuation
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaPolyGraph

variable {F G H : ℤ[X]} {P Q R : ℚ[X]}
variable {M N B n d k h i j q r a b t u v : ℕ}
variable {S T U : Finset ℕ} {x y : ℤ}
open SigmaAtlas (Clears)
variable {A : Finset ℤ[X]} {V E : Finset ℕ} {W : Finset ℚ[X]}

lemma mul_small (a : u^(2*h)≤ N) (b : v^(2*h)≤ N) :
    (u*v)^h≤ N := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul,mul_comm h,mul_pow,sq N]
  exact Nat.mul_le_mul a b

lemma divisors (k h : ℕ) (p : 0< h) :
    ∀ᶠ N : ℕ in atTop,∀ v : ℕ,v≤ N^k → v.divisors.card^h≤ N := by
  obtain ⟨C,_,d⟩ := SigmaThreeMin.exists_card_divisors_pow_le (k:=h*(k+1)) (by
    exact Nat.mul_pos p (Nat.succ_pos _))
  filter_upwards [eventually_ge_atTop C] with N e
  intro v w
  apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero k)).mp
  rw [←pow_mul,pow_succ' N]
  exact (d _).trans (Nat.mul_le_mul e w)

lemma choices_small (d h : ℕ) (p : 0< h) :
    ∀ᶠ N : ℕ in atTop,∀ (A : Finset ℤ[X]) (V : Finset ℕ) (v : ℕ),
    A.card≤ d → V.card≤ charge d (power d) → v≤ N^(d*(d+1)) → (choices A V v).card^h≤ N := by
  filter_upwards [divisors (d*(d+1)) (2*(2*h)) (by omega),eventually_ge_atTop (2^(2*h)),
    eventually_ge_atTop ((charge d (power d))^(2*h)),eventually_ge_atTop ((2*d)^(2*(2*h)))]
    with N b l a g
  intro A V v c j u
  exact (Nat.pow_le_pow_left (choices_size c j v) _).trans
    (SigmaProgression.add_small a (mul_small g (b v u)) l)

#print axioms mul_small
#print axioms divisors
#print axioms choices_small
end
end SigmaContinuation

/-! A common list of polynomial square divisors captures all but a subpower of the parameters in each interval. The list itself has subpower size and works for all output primes. -/

namespace SigmaContinuation
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaPolyGraph

variable {F G H : ℤ[X]} {P Q R : ℚ[X]}
variable {M N B n d k h i j q r a b t u v : ℕ}
variable {S T U : Finset ℕ} {x y : ℤ}
open SigmaAtlas (Clears)
variable {A : Finset ℤ[X]} {V E : Finset ℕ} {W : Finset ℚ[X]}

def Thin (N h : ℕ) (E : Finset ℕ) :=
  ∀ u : ℕ, ∀ S : Finset ℕ, S⊆E → inWindow N u S → S.card^h≤ N

theorem branches (d h : ℕ) (p : 0< h) :
    ∀ᶠ N : ℕ in atTop,∀ P S,Samples N d P S →
    ∃ W : Finset ℚ[X],∃ E : Finset ℕ,W.card^h≤ N ∧ Thin N h E ∧
    ∀ t∈S,t∉E → ∀ r b,Sample N P t r b → Branch P W t r := by
  filter_upwards [windows d (power d) h p,choices_small d h p,
    eventually_ge_atTop 2,eventually_ge_atTop d,eventually_ge_atTop (d^h)]
    with N o z n a b
  intro P S w
  by_cases u : d< S.card
  · obtain ⟨v,m,x,F,c,e⟩ := w.normalize u
    obtain ⟨A,V,f,j,g,y⟩ := e.cases n a
    refine ⟨choices A V v,cutSet N d S A,z A V v f j x,?_,?_⟩
    · intro t T l i
      let U := S.filter (fun q => t≤ q ∧ q≤ t+N ∧ 0< q)
      have y' : T⊆U := by
        intro q k
        obtain ⟨_,_,s⟩ := mem_biUnion.mp (l k)
        exact mem_filter.mpr ⟨(mem_filter.mp s).1,i q k⟩
      by_cases h' : d< U.card
      · have v' : Pack N d (power d) F U :=
          ⟨e.1,h',fun q k => e.2.2 q (mem_filter.mp k).1⟩
        have s : T⊆cutSet N d U A := by
          intro q k
          obtain ⟨G,r,m'⟩ := mem_biUnion.mp (l k)
          exact mem_biUnion.mpr ⟨G,r,mem_filter.mpr ⟨y' k,(mem_filter.mp m').2⟩⟩
        exact (Nat.pow_le_pow_left (card_le_card s) h).trans
          (o F U v' t (fun _ l' => (mem_filter.mp l').2) A f g)
      exact (Nat.pow_le_pow_left ((card_le_card y').trans (not_lt.mp h')) _).trans b
    intro t i l r b' k
    have s : r^2∣(F.eval (t:ℤ)).natAbs := by rw [k.scale c];exact dvd_mul_left _ _
    rcases y t i r k.prime k.large s with g'|⟨G,q,f'|⟨u',v'⟩⟩
    · exact fixed_branch k.prime.pos g'
    · exact (l (mem_biUnion.mpr ⟨G,q,mem_filter.mpr ⟨i,f'⟩⟩)).elim
    exact sampled_branch k c m q u' v'
  exact ⟨∅,S,by simp [Nat.ne_of_gt p],fun _ _ s _ =>
    (Nat.pow_le_pow_left ((card_le_card s).trans (not_lt.mp u)) _).trans b,
    fun _ j l => (l j).elim⟩

#print axioms branches
end
end SigmaContinuation

/-! Lift the square-root list to pairs of rational polynomials. This does not increase its size. The degree of the state bounds the degree of its output at a positive prime sample. -/

namespace SigmaContinuation
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaPolyGraph

variable {F G H : ℤ[X]} {P Q R : ℚ[X]}
variable {M N B n d k h i j q r a b t u v : ℕ}
variable {S T U : Finset ℕ} {x y : ℤ}
open SigmaAtlas (Clears)
variable {A : Finset ℤ[X]} {V E : Finset ℕ} {W : Finset ℚ[X]}
open SigmaTurning (Frame total start finish Run Record Row)
variable {f g : Frame} {D : Finset Frame} {Q₀ A₀ : ℕ → ℕ} {K : ℕ}

lemma row_sample (z : Row N q a) (w : P.eval (t:ℚ)=(a:ℚ)*q^2) :
    Sample N P t q a := ⟨z.primeQ,z.primeA,z.lowQ,w,z.size⟩

def frame (P R : ℚ[X]) : Frame := (R,if h : R^2∣P then h.choose else 0)

lemma Sample.frame (u : Sample N P t r b) (w : R^2∣P) (e : R.eval (t:ℚ)=(r:ℚ)) :
    start (SigmaContinuation.frame P R)=P ∧ Record (SigmaContinuation.frame P R) t r b := by
  have p : start (SigmaContinuation.frame P R)=P := by
    simp only [start,SigmaContinuation.frame,dite_eq_left w]
    exact (mul_comm _ _).trans w.choose_spec.symm
  refine ⟨p,e,?_⟩
  apply mul_right_cancel₀ (show (r:ℚ)^2≠0 from pow_ne_zero 2 (by exact_mod_cast u.prime.ne_zero))
  rw [←u.value]
  have a := congrArg (eval (t:ℚ)) p
  rw [start,eval_mul,eval_pow] at a
  exact (show (SigmaContinuation.frame P R).1.eval (t:ℚ)=(r:ℚ) from e) ▸ a

lemma degree_start (h : Record f t q a) (pq : 0< q) (pa : 0< a) :
    (start f).natDegree=total f := by
  have b : f.1≠0 := by
    intro e
    have := h.1
    rw [e,eval_zero] at this
    exact pq.ne' (by exact_mod_cast this.symm)
  have d : f.2≠0 := by
    intro e
    have := h.2
    rw [e,eval_zero] at this
    exact pa.ne' (by exact_mod_cast this.symm)
  rw [start,natDegree_mul d (pow_ne_zero 2 b),natDegree_pow]
  rfl

lemma degree_finish (f : Frame) : (finish f).natDegree≤ total f := by
  have a : (f.2+1).natDegree≤ f.2.natDegree := by
    simpa only [natDegree_one,max_eq_left (Nat.zero_le _)] using natDegree_add_le f.2 1
  have b : (f.1^2+f.1+1).natDegree≤2*f.1.natDegree := by
    apply natDegree_add_le_of_degree_le _ (by simp)
    exact natDegree_add_le_of_degree_le (natDegree_pow_le) (by omega)
  exact (natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add a b)) (by simp))

#print axioms row_sample
#print axioms Sample.frame
#print axioms degree_start
#print axioms degree_finish
end
end SigmaContinuation

/-! Start the continuation on an arbitrary state polynomial. Its degree bound is also valid for every selected output polynomial. -/

namespace SigmaContinuation
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaPolyGraph

variable {F G H : ℤ[X]} {P Q R : ℚ[X]}
variable {M N B n d k h i j q r a b t u v : ℕ}
variable {S T U : Finset ℕ} {x y : ℤ}
open SigmaAtlas (Clears)
variable {A : Finset ℤ[X]} {V E : Finset ℕ} {W : Finset ℚ[X]}
open SigmaTurning (Frame total start finish Run Record Row)
variable {f g : Frame} {D : Finset Frame} {Q₀ A₀ : ℕ → ℕ} {K : ℕ}

def Entry (N d h : ℕ) :=
  ∀ P : ℚ[X],P.natDegree≤ d →
  ∃ D : Finset Frame, ∃ E : Finset ℕ,D.card^h≤ N ∧ Thin N h E ∧
    (∀ f∈D,(finish f).natDegree≤ d) ∧
    ∀ t≤ N^2,t∉E → ∀ r b,Sample N P t r b →
      ∃ f∈D,start f=P ∧ Record f t r b

theorem entry (d h : ℕ) (l : 0< h) :
    ∀ᶠ N : ℕ in atTop,Entry N d h := by
  filter_upwards [branches d h l] with N o
  intro P y
  let S := (range (N^2+1)).filter (fun t => ∃ r b,Sample N P t r b)
  have v : Samples N d P S := by
    refine ⟨y,?_⟩
    intro t h
    obtain ⟨a,i⟩ := mem_filter.mp h
    exact ⟨Nat.le_of_lt_succ (mem_range.mp a),i⟩
  obtain ⟨W,E,c,g,w⟩ := o P S v
  let D := (W.image (frame P)).filter (fun f => (finish f).natDegree≤ d)
  refine ⟨D,E,(Nat.pow_le_pow_left ((card_filter_le _ _).trans card_image_le) _).trans c,g,
    fun _ k => (mem_filter.mp k).2,?_⟩
  intro t a e r b j
  have i : t∈S := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le a),r,b,j⟩
  obtain ⟨R,x,k,s⟩ := w t i e r b j
  obtain ⟨p,q⟩ := j.frame k s
  refine ⟨frame P R,mem_filter.mpr ⟨mem_image_of_mem _ x,?_⟩,p,q⟩
  apply (degree_finish _).trans
  rwa [←degree_start q j.prime.pos j.other.pos,p]

lemma next_eval (h : Record f t q a) (e : b*r^2+1=(a+1)*(q^2+q+1)) :
    (finish f).eval (t:ℚ)=(b:ℚ)*r^2 := by
  have w : (b:ℚ)*r^2+1=(a+1:ℚ)*(q^2+q+1) := by exact_mod_cast e
  simp only [finish,eval_sub,eval_one,eval_mul,eval_add,eval_pow,h.1,h.2,←w,add_sub_cancel_right]

#print axioms entry
#print axioms next_eval
end
end SigmaContinuation

/-! The same subpower estimate applies locally to all parameter slices. It is stable under a subpower union and addition with the usual exponent budget. -/

namespace SigmaContinuation
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaPolyGraph

variable {F G H : ℤ[X]} {P Q R : ℚ[X]}
variable {M N B n d k h i j q r a b t u v : ℕ}
variable {S T U : Finset ℕ} {x y : ℤ}
open SigmaAtlas (Clears)
variable {A : Finset ℤ[X]} {V E : Finset ℕ} {W : Finset ℚ[X]}
open SigmaTurning (Frame total start finish Run Record Row)
variable {f g : Frame} {D : Finset Frame} {Q₀ A₀ : ℕ → ℕ} {K : ℕ}

lemma Thin.weaken (a : Thin N (2*h) E) : Thin N h E := by
  intro u S s w
  have q := a u S s w
  rcases S.eq_empty_or_nonempty with d|d
  · by_cases p : h=0
    · simpa [p] using q
    simp [d,p]
  exact (Nat.pow_le_pow_right (card_pos.mpr d) (by omega : h≤2*h)).trans q

lemma Thin.union (a : Thin N (2*h) S) (b : Thin N (2*h) T) (p : 2^(2*h)≤ N) :
    Thin N h (S ∪ T) := by
  intro u E x g
  have y := a u (E ∩ S) inter_subset_right (fun i j => g _ (mem_inter.mp j).1)
  have z := b u (E ∩ T) inter_subset_right (fun i j => g _ (mem_inter.mp j).1)
  have o : E⊆(E ∩ S) ∪ (E ∩ T) := by
    intro i j
    rcases mem_union.mp (x j) with q|q
    · exact mem_union_left _ (mem_inter.mpr ⟨j,q⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨j,q⟩)
  exact (Nat.pow_le_pow_left ((card_le_card o).trans (card_union_le _ _)) _).trans
    (SigmaProgression.add_small y z p)

lemma thin_union {α : Type} {U : Finset α} {J : α → Finset ℕ}
    (p : 0< h) (y : U.card^(2*h)≤ N) (e : ∀ j∈U,Thin N (2*h) (J j)) :
    Thin N h (U.biUnion J) := by
  intro u S l a
  apply total (fun j => S ∩ J j) p y
  · intro i j
    obtain ⟨v,g,w⟩ := mem_biUnion.mp (l j)
    exact mem_biUnion.mpr ⟨v,g,mem_inter.mpr ⟨j,w⟩⟩
  intro j r
  exact e j r u _ inter_subset_right (fun i u => a i (mem_inter.mp u).1)

#print axioms Thin.weaken
#print axioms Thin.union
#print axioms thin_union
end
end SigmaContinuation

/-! An exact trajectory of frames is a polynomial identity at each transition. A realization carries the actual prime data at one common input parameter. -/

namespace SigmaContinuation
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaPolyGraph

variable {F G H : ℤ[X]} {P Q R : ℚ[X]}
variable {M N B n d k h i j q r a b t u v : ℕ}
variable {S T U : Finset ℕ} {x y : ℤ}
open SigmaAtlas (Clears)
variable {A : Finset ℤ[X]} {V E : Finset ℕ} {W : Finset ℚ[X]}
open SigmaTurning (Frame total start finish Run Record Row)
variable {f g : Frame} {D : Finset Frame} {Q₀ A₀ : ℕ → ℕ} {K : ℕ}
variable {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}

structure Path (P : ℚ[X]) (K : ℕ) (Z : ℕ → Frame) : Prop where
  first : start (Z 0)=P
  step : ∀ i< K,start (Z (i+1))=finish (Z i)

def Fits (Z : ℕ → Frame) (K t : ℕ) (Q₀ A₀ : ℕ → ℕ) :=
  ∀ i≤ K,Record (Z i) t (Q₀ i) (A₀ i)

def prependFrame (f : Frame) (Z : ℕ → Frame) : ℕ → Frame
  | 0 => f
  | i+1 => Z i

lemma extend (a : start f=P) (b : Path (finish f) K Z) :
    Path P (K+1) (prependFrame f Z) := by
  refine ⟨a,?_⟩
  rintro (_|i) e
  · exact b.first
  exact b.step i (Nat.lt_of_succ_lt_succ e)

lemma extend_fit (a : Record f t (Q₀ 0) (A₀ 0))
    (b : Fits Z K t (fun j => Q₀ (j+1)) (fun j => A₀ (j+1))) :
    Fits (prependFrame f Z) (K+1) t Q₀ A₀ := by
  rintro (_|i) e
  · exact a
  exact b i (Nat.le_of_succ_le_succ e)

def Lifted (N d K h : ℕ) :=
  ∀ P : ℚ[X],P.natDegree≤ d →
    ∃ L : Finset (ℕ → Frame),∃ E : Finset ℕ,L.card^h≤ N ∧ Thin N h E ∧
    ∀ t≤ N^2,t∉E → ∀ Q₀ A₀,Run N K Q₀ A₀ →
      P.eval (t:ℚ)=(A₀ 0:ℚ)*Q₀ 0^2 →
      ∃ Z∈L,Path P K Z ∧ Fits Z K t Q₀ A₀

lemma begin_path (g : Entry N d h) : Lifted N d 0 h := by
  intro P u
  obtain ⟨D,E,a,b,_,w⟩ := g P u
  refine ⟨D.image (fun f _ => f),E,(Nat.pow_le_pow_left card_image_le _).trans a,b,?_⟩
  intro t l i Q₀ A₀ v j
  obtain ⟨f,y,z,r⟩ := w t l i _ _ (row_sample (v.row 0 le_rfl) j)
  exact ⟨_,mem_image_of_mem _ y,⟨z,by omega⟩,by
    intro q e
    have s : q=0 := by omega
    subst q
    exact r⟩

#print axioms extend
#print axioms extend_fit
#print axioms begin_path
end
end SigmaContinuation

/-! Branch on the first frame and apply the next state bound to the shorter suffix. One additional union protects against all the exceptional sets of the suffixes. -/

namespace SigmaContinuation
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaPolyGraph

variable {F G H : ℤ[X]} {P Q R : ℚ[X]}
variable {M N B n d k h i j q r a b t u v : ℕ}
variable {S T U : Finset ℕ} {x y : ℤ}
open SigmaAtlas (Clears)
variable {A : Finset ℤ[X]} {V E : Finset ℕ} {W : Finset ℚ[X]}
open SigmaTurning (Frame total start finish Run Record Row)
variable {f g : Frame} {D : Finset Frame} {Q₀ A₀ : ℕ → ℕ} {K : ℕ}
variable {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}

lemma relax (w : k^(2*h)≤ N) : k^h≤ N := by
  rcases Nat.eq_zero_or_pos k with rfl|a
  · by_cases e : h=0
    · simpa [e] using w
    simp [e]
  exact (Nat.pow_le_pow_right a (by omega : h≤2*h)).trans w

lemma advance (p : 0< h) (n : 2^(2*h)≤ N) (g : Entry N d (2*(2*h)))
    (v : Lifted N d K (2*(2*h))) : Lifted N d (K+1) h := by
  intro P u
  obtain ⟨D,E,a,b,f,w⟩ := g P u
  choose! L V c e m using fun y h' => v (finish y) (f y h')
  let U (y) := (L y).image (prependFrame y)
  refine ⟨D.biUnion U,E ∪ D.biUnion V,?_,b.weaken.union
    (thin_union (by omega) a e) n,?_⟩
  · apply relax
    apply total U (by omega) a (Subset.refl _)
    intro y i
    exact (Nat.pow_le_pow_left card_image_le _).trans (c y i)
  intro t l i Q₀ A₀ r j
  obtain ⟨y,x,z,q⟩ := w t l (fun s => i (mem_union_left _ s)) _ _
    (row_sample (r.row 0 (Nat.zero_le _)) j)
  have s : Run N K (fun u => Q₀ (u+1)) (fun u => A₀ (u+1)) :=
    ⟨fun j h => r.row (j+1) (by omega),fun j h => r.step (j+1) (by omega)⟩
  obtain ⟨Z,δ,o,h⟩ := m y x t l (fun b' => i (mem_union_right _
    (mem_biUnion.mpr ⟨y,x,b'⟩))) _ _ s (next_eval q (r.step 0 (by omega)))
  exact ⟨prependFrame y Z,mem_biUnion.mpr ⟨y,x,mem_image_of_mem _ δ⟩,
    extend z o,extend_fit q h⟩

theorem continuation (d K h : ℕ) (p : 0< h) :
    ∀ᶠ N : ℕ in atTop,Lifted N d K h := by
  induction K generalizing h with
  | zero =>
    filter_upwards [entry d h p] with N g
    exact begin_path g
  | succ K ih =>
    filter_upwards [entry d (2*(2*h)) (by omega),ih (2*(2*h)) (by omega),
      eventually_ge_atTop (2^(2*h))] with N g v n
    exact advance p n g v

#print axioms relax
#print axioms advance
#print axioms continuation
end
end SigmaContinuation

/-! The local exceptional bound is nearly the two-thirds power over the full range for the minimum of the two primes. -/

namespace SigmaContinuation
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaPolyGraph

variable {F G H : ℤ[X]} {P Q R : ℚ[X]}
variable {M N B n d k h i j q r a b t u v : ℕ}
variable {S T U : Finset ℕ} {x y : ℤ}
open SigmaAtlas (Clears)
variable {A : Finset ℤ[X]} {V E : Finset ℕ} {W : Finset ℚ[X]}
open SigmaTurning (Frame total start finish Run Record Row)
variable {f g : Frame} {D : Finset Frame} {Q₀ A₀ : ℕ → ℕ} {K : ℕ}
variable {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}

def clip (N : ℕ) (E : Finset ℕ) := E.filter (fun t => t^3≤ N^5 ∧ 0< t)

lemma Thin.clip_bound (e : Thin N h E) (n : 0< N) (ph : 0< h) :
    (clip N E).card≤ SigmaSkew.cost N h := by
  let S := clip N E
  have d (i) (j : i∈S) : i^3≤ N^5 ∧ 0< i := (mem_filter.mp j).2
  let U := range ((3:ℕ).nthRoot (N^2)+1)
  have t : ∀ i∈S, i/N∈U := by
    intro i hi
    rw [show U=range _ from rfl,mem_range,Nat.lt_succ_iff,Nat.le_nthRoot_iff (by decide : 3≠0)]
    apply Nat.le_of_mul_le_mul_right _ (pow_pos n 3)
    rw [←mul_pow,←pow_add]
    exact (Nat.pow_le_pow_left (Nat.div_mul_le_self i N) 3).trans (d i hi).1
  have c : SigmaSkew.cost N h=h.nthRoot N*U.card := by simp [U,SigmaSkew.cost]
  rw [c]
  apply card_le_mul_card_image_of_maps_to (f:=fun i => i/N) t
  intro k _
  apply (Nat.le_nthRoot_iff ph.ne').mpr
  apply e (k*N)
  · exact fun i j => (mem_filter.mp (mem_filter.mp j).1).1
  intro i j
  obtain ⟨y,f⟩ := mem_filter.mp j
  subst k
  have v := Nat.mod_add_div i N
  rw [mul_comm] at v
  have r := Nat.mod_lt i n
  exact ⟨Nat.div_mul_le_self i N,by omega,(d i y).2⟩

lemma Thin.small (e : Thin N (6*h) E) (u : 0< h) (n : 56^(6*h)≤ N) :
    (clip N E).card^(3*h)≤ N^(2*h+1) := by
  have m := e.clip_bound (lt_of_lt_of_le (by positivity) n) (by omega)
  exact SigmaSkew.pay u n (by omega)

lemma min_fit (g : Row N q a) : (min q a)^3≤ N^5 ∧ 0< min q a := by
  refine ⟨?_,lt_min g.primeQ.pos g.primeA.pos⟩
  rw [pow_succ']
  exact (Nat.mul_le_mul (min_le_right _ _) (Nat.pow_le_pow_left (min_le_left _ _) 2)).trans g.size

#print axioms Thin.clip_bound
#print axioms Thin.small
#print axioms min_fit
end
end SigmaContinuation

/-! The weighted degree is preserved along the whole polynomial path, including when a coordinate is constant. Positivity at a realized point rules out zero factors. -/

namespace SigmaContinuation
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaPolyGraph

variable {F G H : ℤ[X]} {P Q R : ℚ[X]}
variable {M N B n d k h i j q r a b t u v : ℕ}
variable {S T U : Finset ℕ} {x y : ℤ}
open SigmaAtlas (Clears)
variable {A : Finset ℤ[X]} {V E : Finset ℕ} {W : Finset ℚ[X]}
open SigmaTurning (Frame total start finish Run Record Row)
variable {f g : Frame} {D : Finset Frame} {Q₀ A₀ : ℕ → ℕ} {K : ℕ}
variable {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}

lemma finish_exact (h : Record f t q a) : (finish f).natDegree=total f := by
  have j : (f.2+1).natDegree=f.2.natDegree := by
    exact natDegree_add_one
  have y : (f.1^2+f.1+1).natDegree=2*f.1.natDegree := by
    rw [natDegree_add_one]
    rcases Nat.eq_zero_or_pos f.1.natDegree with d|d
    · have u := natDegree_add_le (f.1^2) f.1
      rw [natDegree_pow,d] at u
      omega
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_pow];omega),natDegree_pow]
  have p : f.2+1≠0 := by
    intro e
    have w := congrArg (eval (t:ℚ)) e
    rw [eval_add,eval_one,eval_zero,h.2] at w
    linarith [show (0:ℚ)≤ a by positivity]
  have b : f.1^2+f.1+1≠0 := by
    intro e
    have w := congrArg (eval (t:ℚ)) e
    rw [eval_add,eval_add,eval_pow,eval_one,eval_zero,h.1] at w
    linarith [show (0:ℚ)≤ q by positivity,sq_nonneg (q:ℚ)]
  have x : ((f.2+1)*(f.1^2+f.1+1)).natDegree=total f := by
    rw [natDegree_mul p b,j,y]
    rfl
  rcases Nat.eq_zero_or_pos (total f) with o|o
  · exact Nat.le_antisymm (degree_finish f) (by omega)
  rw [finish,sub_eq_add_neg,natDegree_add_eq_left_of_natDegree_lt _,x]
  rw [x,natDegree_neg,natDegree_one]
  exact o

lemma preserved (g : Run N K Q₀ A₀) (w : Path P K Z) (s : Fits Z K t Q₀ A₀) :
    ∀ i≤ K,total (Z i)=P.natDegree := by
  intro i
  induction i with
  | zero =>
    intro b
    have k := g.row 0 b
    rw [←degree_start (s _ b) k.primeQ.pos k.primeA.pos,w.first]
  | succ i ih =>
    intro b
    have k := g.row _ b
    rw [←degree_start (s _ b) k.primeQ.pos k.primeA.pos,w.step i b,
      finish_exact (s i (by omega)),ih (by omega)]

#print axioms finish_exact
#print axioms preserved
end
end SigmaContinuation

/-! A single visit to a rational polynomial graph forces a polynomial continuation of every fixed length, with a common exceptional list of initial pairs of size at most N to the power (2h+1)/(3h). -/

namespace SigmaContinuation
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaPolyGraph

variable {F G H : ℤ[X]} {P Q R : ℚ[X]}
variable {M N B n d k h i j q r a b t u v : ℕ}
variable {S T U : Finset ℕ} {x y : ℤ}
open SigmaAtlas (Clears)
variable {A : Finset ℤ[X]} {V E : Finset ℕ} {W : Finset ℚ[X]}
open SigmaTurning (Frame total start finish Run Record Row)
variable {f g : Frame} {D : Finset Frame} {Q₀ A₀ : ℕ → ℕ} {K : ℕ}
variable {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}

lemma min_upper (e : Row N q a) : min q a≤ N^2 :=
  (min_le_left q a).trans
    (SigmaThreeMin.Row.base ⟨e.primeQ,e.primeA,e.lowQ,e.lowA,e.size⟩)

def Tracks (N K : ℕ) (f : Frame) (L : Finset (ℕ → Frame)) (U : Finset (ℕ × ℕ)) :=
  ∀ Q₀ A₀,Run N K Q₀ A₀ →
    Record f (min (Q₀ 0) (A₀ 0)) (Q₀ 0) (A₀ 0) → (Q₀ 0,A₀ 0)∉U →
      ∃ Z∈L,Z 0=f ∧ Path (start f) K Z ∧ Fits Z K (min (Q₀ 0) (A₀ 0)) Q₀ A₀ ∧
        ∀ i≤ K,total (Z i)=total f

theorem follow (d K h : ℕ) (p : 0< h) : ∀ᶠ N : ℕ in atTop,
    ∀ f : Frame,total f≤ d →
    ∃ L : Finset (ℕ → Frame), ∃ U : Finset (ℕ × ℕ),L.card^(6*h)≤ N ∧
      U.card^(3*h)≤ N^(2*h+1) ∧ Tracks N (K+1) f L U := by
  filter_upwards [continuation d K (6*h) (by omega),eventually_ge_atTop (56^(6*h))]
    with N g n
  intro f l
  obtain ⟨L,E,u,c,w⟩ := g (finish f) ((degree_finish f).trans l)
  refine ⟨L.image (prependFrame f),(clip N E).image (SigmaTurning.pick f),
    (Nat.pow_le_pow_left card_image_le _).trans u,
    (Nat.pow_le_pow_left card_image_le _).trans (c.small p n),?_⟩
  intro Q₀ A₀ r i z
  have j := r.row 0 (Nat.zero_le _)
  have a : min (Q₀ 0) (A₀ 0)∉E := fun b =>
    z (mem_image.mpr ⟨_,mem_filter.mpr ⟨b,min_fit j⟩,i.pick_eq⟩)
  have s : Run N K (fun u => Q₀ (u+1)) (fun u => A₀ (u+1)) :=
    ⟨fun v o => r.row (v+1) (by omega),fun v o => r.step (v+1) (by omega)⟩
  obtain ⟨Z,y,b,m⟩ := w _ (min_upper j) a _ _ s (next_eval i (r.step 0 (by omega)))
  have v := extend (f:=f) rfl b
  have t := extend_fit i m
  refine ⟨prependFrame f Z,mem_image_of_mem _ y,rfl,v,t,?_⟩
  intro x o
  exact (preserved r v t x o).trans (degree_start i j.primeQ.pos j.primeA.pos)

#print axioms min_upper
#print axioms follow
end
end SigmaContinuation
