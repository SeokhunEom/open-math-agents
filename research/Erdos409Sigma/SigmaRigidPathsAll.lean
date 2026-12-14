import SigmaContinuationAll

/-! Reduction at a large prime either restricts every integral input to a short list of residues or evaluates the rational polynomial faithfully on those inputs. -/

namespace SigmaRigidPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaContinuation

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ}

def Faithful (P : ℚ[X]) (G : (ZMod p)[X]) :=
  G.natDegree≤ P.natDegree ∧ ∀ t q : ℕ,P.eval (t:ℚ)=(q:ℚ) →
    G.eval (t:ZMod p)=(q:ZMod p)

lemma reduce (l : B^24≤ p) (m : p.Prime) (P : ℚ[X]) :
    (∃ S : Finset ℕ,S.card≤ P.natDegree*(B^18+1) ∧
      ∀ t q : ℕ,t≤ B^42 → P.eval (t:ℚ)=(q:ℚ) → t∈S) ∨
    (∃ G : (ZMod p)[X],Faithful P G) := by
  let : Fact p.Prime := ⟨m⟩
  obtain ⟨d,F,u,g⟩ := SigmaAtlas.primitive P m
  let H := F.map (Int.castRingHom (ZMod p))
  have a : H.natDegree≤ P.natDegree := by
    apply natDegree_map_le.trans
    rw [←natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) (by exact Int.cast_injective) F,u]
    exact natDegree_C_mul_le _ _
  have e (t q : ℕ) (w : P.eval (t:ℚ)=(q:ℚ)) :
      H.eval (t:ZMod p)=(d:ZMod p)*q := by
    have f : F.eval (t:ℤ)=(d:ℤ)*q := by
      apply Int.cast_injective (α:=ℚ)
      rw [←cast_eval,u,eval_mul,eval_C,w]
      push_cast
      rfl
    have y := eval_map_apply (p:=F) (Int.castRingHom (ZMod p)) (t:ℤ)
    rw [f] at y
    simpa [H] using y
  by_cases j : p∣d
  · obtain ⟨S,b,t⟩ := SigmaAtlas.root_list (g j) l
    exact .inl ⟨S,b.trans (Nat.mul_le_mul_right _ a),fun i q k w => t i k
      (by change H.eval _=_; rw [e i q w,(ZMod.natCast_eq_zero_iff d p).mpr j,zero_mul])⟩
  refine .inr ⟨C (d:ZMod p)⁻¹*H,(natDegree_C_mul_le _ _).trans a,?_⟩
  intro t q w
  rw [eval_mul,eval_C,e t q w,←mul_assoc,inv_mul_cancel₀
    (mt (ZMod.natCast_eq_zero_iff d p).mp j),one_mul]

#print axioms reduce
end
end SigmaRigidPaths

/-! Taking the inverse image of a small list under a nonconstant rational polynomial costs at most its degree. We only need the positive-degree cases. -/

namespace SigmaRigidPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaContinuation

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ}

lemma fiber (P : ℚ[X]) (q : ℕ) (d : 0< P.natDegree) :
    ∃ S : Finset ℕ,S.card≤ P.natDegree ∧ ∀ t : ℕ,P.eval (t:ℚ)=(q:ℚ) → t∈S := by
  let R := P-C (q:ℚ)
  have a : R.natDegree=P.natDegree := by
    unfold R
    rw [sub_eq_add_neg,natDegree_add_eq_left_of_natDegree_lt
      (by rw [natDegree_neg,natDegree_C];exact d)]
  have b : R≠0 := SigmaTurning.nz_polynomial (by omega)
  refine ⟨R.roots.toFinset.image (fun s => s.num.toNat),card_image_le.trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq a)),?_⟩
  intro t j
  exact mem_image.mpr ⟨(t:ℚ),Multiset.mem_toFinset.mpr ((mem_roots b).mpr
    (by simp [Polynomial.IsRoot,R,j])),by simp⟩

lemma one_residue (l : B^24≤ p) (m : p.Prime) (P : ℚ[X]) (x : ZMod p) :
    ∃ S : Finset ℕ,S.card≤ P.natDegree*(B^18+1) ∧
    ∀ t q : ℕ,q≤ B^42 → 0< P.natDegree → P.eval (t:ℚ)=(q:ℚ) →
      (q:ZMod p)=x → t∈S := by
  by_cases d : 0< P.natDegree
  · let : Fact p.Prime := ⟨m⟩
    have z : (X-C x : (ZMod p)[X])≠0 := X_sub_C_ne_zero _
    obtain ⟨V,c,j⟩ := SigmaAtlas.root_list z l
    rw [natDegree_X_sub_C,one_mul] at c
    choose F a b using fun i => fiber P i d
    refine ⟨V.biUnion F,?_,?_⟩
    · rw [mul_comm]
      exact (card_biUnion_le_card_mul _ _ _ (fun q _ => a q)).trans (Nat.mul_le_mul_right _ c)
    intro t q u _ w v
    exact mem_biUnion.mpr ⟨q,j q u (by simp [v]),b q t w⟩
  exact ⟨∅,Nat.zero_le _,fun _ _ _ h => (d h).elim⟩

#print axioms fiber
#print axioms one_residue
end
end SigmaRigidPaths

/-! A polynomial transition that vanishes identically modulo a prime makes both reduced input coordinates constant. -/

namespace SigmaRigidPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaContinuation

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ}

variable {F₁ F₂ : (ZMod p)[X]}

def out (F₁ F₂ : (ZMod p)[X]) := (F₂+1)*(F₁^2+F₁+1)-1

lemma out_degree (x : Faithful f.1 F₁) (y : Faithful f.2 F₂) :
    (out F₁ F₂).natDegree≤ total f := by
  have a : (F₂+1).natDegree≤ f.2.natDegree :=
    natDegree_add_le_of_degree_le y.1 (by simp)
  have b : (F₁^2+F₁+1).natDegree≤2*f.1.natDegree := by
    apply natDegree_add_le_of_degree_le _ (by simp)
    exact natDegree_add_le_of_degree_le (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 x.1))
      (by have := x.1;omega)
  exact (natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add a b)) (by simp))

lemma vanish [Fact p.Prime] (u : out F₁ F₂=0) :
    F₁.natDegree=0 ∧ F₂.natDegree=0 := by
  have j : (F₂+1)*(F₁^2+F₁+1)=1 := sub_eq_zero.mp u
  have g : (F₂+1)*(F₁^2+F₁+1)≠0 := by rw [j]; exact one_ne_zero
  have w := natDegree_mul (left_ne_zero_of_mul g) (right_ne_zero_of_mul g)
  rw [j,natDegree_one] at w
  constructor
  · by_contra! h
    have a : F₁.natDegree < (F₁^2).natDegree := by rw [natDegree_pow];omega
    have b := natDegree_add_eq_left_of_natDegree_lt a
    have c : (1:(ZMod p)[X]).natDegree < (F₁^2+F₁).natDegree := by
      rw [natDegree_one,b];omega
    rw [natDegree_add_eq_left_of_natDegree_lt c,b] at w
    omega
  by_contra! h
  have b : (1:(ZMod p)[X]).natDegree < F₂.natDegree := by rw [natDegree_one];omega
  rw [natDegree_add_eq_left_of_natDegree_lt b] at w
  omega

#print axioms out_degree
#print axioms vanish
end
end SigmaRigidPaths

/-! If one nonconstant coordinate is small, divisibility of the next state by a prescribed large prime has a short list of possible parameters. This includes identically vanishing reductions. -/

namespace SigmaRigidPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaContinuation

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ}

def Short (B : ℕ) (f : Frame) (q a : ℕ) :=
  (q≤ B^42 ∧ 0< f.1.natDegree) ∨ (a≤ B^42 ∧ 0< f.2.natDegree)

theorem sieve (l : B^24≤ p) (m : p.Prime) (f : Frame) :
    ∃ S : Finset ℕ,S.card≤ total f*(B^18+1) ∧
    ∀ t q a s : ℕ,t≤ B^42 → Record f t q a → Short B f q a →
      p∣s → s+1=(a+1)*(q^2+q+1) → t∈S := by
  let : Fact p.Prime := ⟨m⟩
  rcases reduce l m f.1 with ⟨S,b,e⟩|⟨F₁,x⟩
  · exact ⟨S,b.trans (Nat.mul_le_mul_right _ (by unfold total; omega)),
      fun t q a _ k z _ _ _ => e t q k z.1⟩
  rcases reduce l m f.2 with ⟨S,b,e⟩|⟨F₂,y⟩
  · exact ⟨S,b.trans (Nat.mul_le_mul_right _ (by unfold total; omega)),
      fun t q a _ k z _ _ _ => e t a k z.2⟩
  by_cases h : out F₁ F₂=0
  · obtain ⟨c,d⟩ := vanish h
    obtain ⟨S,g,w⟩ := one_residue l m f.1 (F₁.coeff 0)
    obtain ⟨T,j,o⟩ := one_residue l m f.2 (F₂.coeff 0)
    refine ⟨S∪T,(card_union_le _ _).trans ((Nat.add_le_add g j).trans ?_),?_⟩
    · rw [←add_mul]
      exact Nat.mul_le_mul_right _ (by unfold total; omega)
    intro t q a s k z i _ _
    rcases i with ⟨e,b⟩|⟨e,b⟩
    · apply mem_union_left _ (w t q e b z.1 ?_)
      have u := x.2 t q z.1
      rw [eq_C_of_natDegree_eq_zero c,eval_C] at u
      exact u.symm
    apply mem_union_right _ (o t a e b z.2 ?_)
    have u := y.2 t a z.2
    rw [eq_C_of_natDegree_eq_zero d,eval_C] at u
    exact u.symm
  obtain ⟨S,g,w⟩ := SigmaAtlas.root_list h l
  refine ⟨S,g.trans (Nat.mul_le_mul_right _ (out_degree x y)),?_⟩
  intro t q a s k z _ j v
  apply w t k
  have r := congrArg (fun n : ℕ => (n:ZMod p)) v
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,
    (ZMod.natCast_eq_zero_iff _ _).mpr j,zero_add] at r
  simp only [out,eval_sub,eval_add,eval_pow,eval_mul,eval_one,x.2 t q z.1,y.2 t a z.2,
    ←r,sub_self]

#print axioms sieve
end
end SigmaRigidPaths

/-! Use the first constant coordinate after the initial row. At its predecessor some nonconstant coordinate attains the smaller prime. -/

namespace SigmaRigidPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaContinuation

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ}

def Live (f : Frame) := 0< f.1.natDegree ∧ 0< f.2.natDegree

def Active (K : ℕ) (Z : ℕ → Frame) := ∀ i : ℕ,i< K → Live (Z (i+1))

lemma first_failure (x : ¬Active K Z) :
    ∃ i : ℕ,i< K ∧ ¬Live (Z (i+1)) ∧ (i=0 ∨ Live (Z i)) := by
  unfold Active at x
  push Not at x
  obtain ⟨y,w⟩ := Nat.find_spec x
  refine ⟨Nat.find x,y,w,?_⟩
  generalize h : Nat.find x=i
  cases i with
  | zero => exact .inl rfl
  | succ i =>
    right
    by_contra g
    exact Nat.find_min x (m:=i) (by omega) ⟨by omega,g⟩

lemma at_small (e : Scale B N) (r : Row N q a) (x : Live f ∨
    ((f.1=X ∨ f.2=X) ∧ Record f (min q a) q a)) : Short B f q a := by
  have j := e.short r
  rcases x with ⟨u,v⟩|⟨h|h,w⟩
  · unfold Short
    omega
  · have k := w.1
    rw [h,eval_X] at k
    rw [Nat.cast_injective k] at j
    exact .inl ⟨j,by rw [h,natDegree_X]; omega⟩
  have k := w.2
  rw [h,eval_X] at k
  rw [Nat.cast_injective k] at j
  exact .inr ⟨j,by rw [h,natDegree_X]; omega⟩

lemma fixed_prime (h : ¬Live f) (e : Record f t q a) (r : Row N q a) :
    ∃ p : ℕ,N< p ∧ p.Prime ∧ ∀ u r b : ℕ,Record f u r b → p∣b*r^2 := by
  by_cases k : f.1.natDegree=0
  · refine ⟨q,r.lowQ,r.primeQ,?_⟩
    intro u s b z
    rw [←(SigmaAtlas.constant e.1 k).symm.trans (SigmaAtlas.constant z.1 k)]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : (2:ℕ)≠0)) _
  have j : f.2.natDegree=0 := by unfold Live at h;omega
  refine ⟨a,r.lowA,r.primeA,?_⟩
  intro u s b z
  rw [←(SigmaAtlas.constant e.2 j).symm.trans (SigmaAtlas.constant z.2 j)]
  exact dvd_mul_right _ _

#print axioms first_failure
#print axioms at_small
#print axioms fixed_prime
end
end SigmaRigidPaths

/-! Every path that has a constant coordinate later can be paid for by at most five short residue lists. Their union is independent of the realization and the position of the first failure. -/

namespace SigmaRigidPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaContinuation

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ}

def Realizes (N K : ℕ) (f : Frame) (Z : ℕ → Frame) (Q₀ A₀ : ℕ → ℕ) :=
  Run N K Q₀ A₀ ∧ Z 0=f ∧ Fits Z K (min (Q₀ 0) (A₀ 0)) Q₀ A₀ ∧
    ∀ i≤ K,total (Z i)=total f

lemma remove (e : Scale B N) (K : ℕ) (x : f.1=X ∨ f.2=X)
    (d : total f≤5) (Z : ℕ → Frame) :
    ∃ J : Finset (ℕ × ℕ),J.card≤5*(B^18+1) ∧
    ∀ Q₀ A₀,Realizes N K f Z Q₀ A₀ → (Q₀ 0,A₀ 0)∉J → Active K Z := by
  by_cases k : Active K Z
  · exact ⟨∅,Nat.zero_le _,fun _ _ _ _ => k⟩
  by_cases u : ∃ Q₀ A₀,Realizes N K f Z Q₀ A₀
  swap
  · exact ⟨∅,Nat.zero_le _,fun Q₀ A₀ j _ => (u ⟨Q₀,A₀,j⟩).elim⟩
  obtain ⟨i,h,g,b⟩ := first_failure k
  obtain ⟨Q,A,v,_,y,l⟩ := u
  obtain ⟨p,o,w,j⟩ := fixed_prime g (y _ h) (v.row _ h)
  obtain ⟨S,c,m⟩ := sieve (e.lower.trans o.le) w (Z i)
  rw [l _ h.le] at c
  refine ⟨S.image (SigmaTurning.pick f),card_image_le.trans
    (c.trans (Nat.mul_le_mul_right _ d)),?_⟩
  rintro Q₀ A₀ ⟨r,z,F,_⟩ a
  have s := F 0 (Nat.zero_le _)
  rw [z] at s
  have t : Short B (Z i) (Q₀ i) (A₀ i) := by
    apply at_small e (r.row i h.le)
    rcases b with rfl|b
    · rw [z]
      exact .inr ⟨x,s⟩
    exact .inl b
  have k' := m _ _ _ _ (e.short (r.row _ (Nat.zero_le _))) (F _ h.le) t
    (j _ _ _ (F _ h)) (r.step _ h)
  exact (a (mem_image.mpr ⟨_,k',s.pick_eq⟩)).elim

lemma collect (e : Scale B N) (K : ℕ) (x : f.1=X ∨ f.2=X)
    (d : total f≤5) (L : Finset (ℕ → Frame)) :
    ∃ J : Finset (ℕ × ℕ),J.card≤ L.card*(5*(B^18+1)) ∧
    ∀ Z∈L,∀ Q₀ A₀,Realizes N K f Z Q₀ A₀ → (Q₀ 0,A₀ 0)∉J → Active K Z := by
  choose F a b using fun Z => remove e K x d Z
  refine ⟨L.biUnion F,card_biUnion_le_card_mul _ _ _ (fun Z _ => a Z),?_⟩
  intro Z m Q₀ A₀ w j
  exact b Z _ _ w (fun h => j (mem_biUnion.mpr ⟨Z,m,h⟩))

#print axioms remove
#print axioms collect
end
end SigmaRigidPaths

/-! Both the original exceptional set and the union of all lists for inactive paths have power savings. The choice h at least five keeps the number of paths below B. -/

namespace SigmaRigidPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaContinuation

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ}

set_option exponentiation.threshold 600 in
lemma count {U V : Finset (ℕ × ℕ)} (s : Scale B N) (n : 10≤ B) (p : 5≤ h)
    (a : L.card^(6*h)≤ N) (b : U.card^(3*h)≤ N^(2*h+1))
    (c : V.card≤ L.card*(5*(B^18+1))) : (U∪V).card^8≤ N^7 := by
  have e : 0< B := by omega
  have j : L.card≤ B := by
    apply le_of_pow_le_pow_left₀ (show 6*h≠0 by omega) (Nat.zero_le _)
    exact (a.trans s.upper).trans (Nat.pow_le_pow_right e (by omega))
  have u : U.card≤ B^19 := by
    apply le_of_pow_le_pow_left₀ (show 3*h≠0 by omega) (Nat.zero_le _)
    apply (b.trans (Nat.pow_le_pow_left s.upper _)).trans
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right e (by omega)
  have v : V.card≤ B^20 := by
    have g : 0< B^18 := pow_pos e _
    apply (c.trans (Nat.mul_le_mul_right _ j)).trans
    rw [pow_succ' B 19,pow_succ' B 18]
    exact Nat.mul_le_mul_left _ ((show 5*(B^18+1)≤10*B^18 by omega).trans
      (Nat.mul_le_mul_right _ n))
  have w : (U∪V).card≤ B^21 := by
    apply (card_union_le _ _).trans
    have x : B^19≤ B^20 := Nat.pow_le_pow_right e (by decide)
    rw [pow_succ' B 20]
    exact (show U.card+V.card≤10*B^20 by omega).trans (Nat.mul_le_mul_right _ n)
  exact (Nat.pow_le_pow_left w 8).trans
    ((pow_mul B 21 8).symm.le.trans ((pow_mul B 24 7).le.trans
      (Nat.pow_le_pow_left s.lower 7)))

structure Follows (N K : ℕ) (f : Frame) (Z : ℕ → Frame) (Q₀ A₀ : ℕ → ℕ) : Prop where
  run : Run N K Q₀ A₀
  begin_at : Z 0=f
  path : Path (start f) K Z
  fits : Fits Z K (min (Q₀ 0) (A₀ 0)) Q₀ A₀
  degrees : ∀ i≤ K,total (Z i)=total f
  active : Active K Z

theorem active_list (K h : ℕ) (p : 5≤ h) : ∀ᶠ N : ℕ in atTop,
    ∀ f : Frame,(f.1=X ∨ f.2=X) → total f≤5 →
    ∃ L : Finset (ℕ → Frame),∃ J : Finset (ℕ × ℕ),L.card^(6*h)≤ N ∧ J.card^8≤ N^7 ∧
    ∀ Q₀ A₀,Run N (K+1) Q₀ A₀ →
      Record f (min (Q₀ 0) (A₀ 0)) (Q₀ 0) (A₀ 0) → (Q₀ 0,A₀ 0)∉J →
      ∃ Z∈L,Follows N (K+1) f Z Q₀ A₀ := by
  filter_upwards [SigmaTurning.scales 10,follow 5 K h (by omega)] with N m w
  obtain ⟨B,n,s⟩ := m
  intro f x d
  obtain ⟨L,U,a,b,t⟩ := w _ d
  obtain ⟨V,c,j⟩ := collect s (K+1) x d L
  refine ⟨L,U∪V,a,count s n p a b c,?_⟩
  intro Q A r e z
  obtain ⟨Z,g,y,k,l,o⟩ := t _ _ r e (fun h => z (mem_union_left _ h))
  exact ⟨Z,g,r,y,k,l,o,j Z g _ _ ⟨r,y,l,o⟩ (fun h => z (mem_union_right _ h))⟩

#print axioms count
#print axioms active_list
end
end SigmaRigidPaths

/-! Two successive transitions of affine pairs in the same parameter give a forbidden nonzero line direction at three integer rows. -/

namespace SigmaRigidPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaContinuation

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ}

open SigmaAtlas (Affine)

lemma at_line (d : Affine f) (e : Affine g) (j : start g=finish f)
    (x : Record f t q a) (z : Record g t r b) (s : ℚ) :
    SigmaFlat.RowAt ((q:ℤ):ℚ) ((r:ℤ):ℚ) ((a:ℤ):ℚ) ((b:ℤ):ℚ)
      (f.1.coeff 1) (g.1.coeff 1) (f.2.coeff 1) (g.2.coeff 1) s := by
  have w := congrArg (eval ((t:ℚ)+s*1)) j.symm
  simp only [finish,start,eval_sub,eval_add,eval_mul,eval_pow,eval_one,
    SigmaAtlas.affine_shift d.1,SigmaAtlas.affine_shift d.2,
    SigmaAtlas.affine_shift e.1,SigmaAtlas.affine_shift e.2,
    x.1,x.2,z.1,z.2,one_mul] at w
  unfold SigmaFlat.RowAt SigmaFlat.norm
  push_cast
  exact (sub_eq_iff_eq_add.mp w).symm

variable {s c : ℕ} {f' : Frame}

theorem not_three (n : 3≤ N) (d : Affine f) (e : Affine g) (j : Affine f')
    (x : start g=finish f) (y : start f'=finish g) (h : Record f u q a)
    (k : Record g u r b) (t : Record f' u s c)
    (m : Row N q a) (l : Row N r b) (o : Row N s c) : False := by
  have i := at_line d e x h k
  have i' := at_line e j y k t
  have a' := m.primeA.pos
  have b' := l.primeA.pos
  have c' := o.primeA.pos
  have r' := l.primeQ.pos
  have r3 := l.lowQ
  have b3 := l.lowA
  have ng : ¬3 ∣ (r:ℤ) := by
    intro g
    have j : 3 ∣ r := by exact_mod_cast g
    rcases (Nat.dvd_prime l.primeQ).mp j with t|t <;> omega
  have z := (SigmaFlat.two i i' (by omega) (by omega) (by omega) (by omega)
    ((Int.odd_coe_nat r).mpr (l.primeQ.odd_of_ne_two (by omega)))
    ((Int.odd_coe_nat b).mpr (l.primeA.odd_of_ne_two (by omega))) ng).1
  rw [← d.1] at z
  exact leadingCoeff_ne_zero.mpr (SigmaTurning.nz_polynomial (by rw [d.1];omega)) z

#print axioms at_line
#print axioms not_three
end
end SigmaRigidPaths

/-! The preserved weighted degree is four or five. It enforces a unique choice of linear parameter at every row, including the first. -/

namespace SigmaRigidPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaContinuation

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ}

def Nonlinear (f : Frame) :=
  (f.1.natDegree=1 ∧ (f.2.natDegree=2 ∨ f.2.natDegree=3)) ∨
  (f.2.natDegree=1 ∧ f.1.natDegree=2)

lemma Follows.range (g : Follows N K f Z Q₀ A₀) (n : 3≤ N) (u : 3≤ K)
    (b : total f≤5) : total f=4 ∨ total f=5 := by
  by_contra w
  have a (i : ℕ) (j : i< K) : SigmaAtlas.Affine (Z (i+1)) := by
    have h := g.degrees (i+1) j
    obtain ⟨x,y⟩ := g.active i j
    unfold total at h
    unfold SigmaAtlas.Affine
    unfold total at w b
    omega
  have l : 1≤ K := by omega
  have r : 2≤ K := by omega
  exact not_three n (a 0 l) (a 1 r) (a 2 u) (g.path.step 1 r) (g.path.step 2 u)
    (g.fits 1 l) (g.fits 2 r) (g.fits 3 u) (g.run.row 1 l) (g.run.row 2 r)
    (g.run.row 3 u)

lemma Follows.nonlinear (g : Follows N K f Z Q₀ A₀) (n : 3≤ N) (u : 3≤ K)
    (x : f.1=X ∨ f.2=X) (b : total f≤5) (j : i≤ K) : Nonlinear (Z i) := by
  have r := g.range n u b
  cases i with
  | zero =>
    rw [g.begin_at]
    unfold total at r
    unfold Nonlinear
    rcases x with x|x <;> rw [x,natDegree_X] at r ⊢ <;> omega
  | succ i =>
    have d := g.degrees _ j
    obtain ⟨v,w⟩ := g.active i j
    unfold total at d
    unfold total at r
    unfold Nonlinear
    omega

lemma Nonlinear.live (m : Nonlinear f) : Live f := by
  unfold Nonlinear at m
  unfold Live
  omega

#print axioms Follows.range
#print axioms Follows.nonlinear
#print axioms Nonlinear.live
end
end SigmaRigidPaths

/-! Normalize by the unique degree-one coordinate. The inverse exists over the rationals independently of its height and the sign of the slope. -/

namespace SigmaRigidPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaContinuation

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ}

def axis (f : Frame) := if f.1.natDegree=1 then f.1 else f.2
def arg (f : Frame) (q a : ℕ) := if f.1.natDegree=1 then q else a
def invLine (P : ℚ[X]) := C (P.coeff 1)⁻¹*(X-C (P.coeff 0))

lemma inverse (w : P.natDegree=1) :
    P.comp (invLine P)=X ∧ (invLine P).comp P=X ∧ (invLine P).natDegree=1 := by
  have m : P.coeff 1≠0 := by
    rw [←w]
    exact leadingCoeff_ne_zero.mpr (SigmaTurning.nz_polynomial (by omega))
  have v (s : ℚ) : P.eval s=P.coeff 1*s+P.coeff 0 := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one w.le,eval_add,eval_mul,eval_C,eval_X,eval_C]
  have y (s : ℚ) : (invLine P).eval s=(P.coeff 1)⁻¹*(s-P.coeff 0) := by
    simp [invLine]
  have j : P.comp (invLine P)=X := by
    apply Polynomial.funext
    intro s
    rw [eval_comp,v,y,eval_X,←mul_assoc,mul_inv_cancel₀ m,one_mul,sub_add_cancel]
  refine ⟨j,?_,?_⟩
  · apply Polynomial.funext
    intro s
    rw [eval_comp,y,v,eval_X,add_sub_cancel_right,←mul_assoc,inv_mul_cancel₀ m,one_mul]
  have h := congrArg natDegree j
  rwa [natDegree_comp,w,natDegree_X,one_mul] at h

def chart (f : Frame) : Frame := (f.1.comp (invLine (axis f)),f.2.comp (invLine (axis f)))

lemma Nonlinear.axis_degree (m : Nonlinear f) : (axis f).natDegree=1 := by
  unfold axis
  rcases m with ⟨h,_⟩|⟨h,d⟩
  · simp [h]
  simp [d,h]

lemma Nonlinear.chart_degree (m : Nonlinear f) : total (chart f)=total f := by
  simp [total,chart,natDegree_comp,(inverse m.axis_degree).2.2]

lemma Nonlinear.model (m : Nonlinear f) : SigmaTurning.Model (chart f) := by
  rcases m with ⟨h,w⟩|⟨h,d⟩
  · left
    simp only [chart,axis,ite_eq_left h,(inverse h).1,natDegree_comp,(inverse h).2.2,mul_one,true_and]
    exact w
  right
  simp [chart,axis,d,(inverse h).1,natDegree_comp,(inverse h).2.2]

lemma axis_value (m : Record f t q a) : (axis f).eval (t:ℚ)=(arg f q a:ℚ) := by
  unfold axis arg
  split <;> [exact m.1;exact m.2]

lemma Nonlinear.undo (m : Nonlinear f) (r : Record f t q a) :
    (invLine (axis f)).eval (arg f q a:ℚ)=(t:ℚ) := by
  rw [←axis_value r,←eval_comp,(inverse m.axis_degree).2.1,eval_X]

lemma Nonlinear.record (m : Nonlinear f) (r : Record f t q a) :
    Record (chart f) (arg f q a) q a := by
  simpa only [Record,chart,eval_comp,m.undo r] using (show Record f t q a from r)

#print axioms inverse
#print axioms Nonlinear.axis_degree
#print axioms Nonlinear.chart_degree
#print axioms Nonlinear.model
#print axioms axis_value
#print axioms Nonlinear.undo
#print axioms Nonlinear.record
end
end SigmaRigidPaths

/-! The normalized charts of the whole path form a walk. Each of its links is an identity in the new input coordinate, with the recorded primes as parameters. -/

namespace SigmaRigidPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaContinuation

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ}

open SigmaTurning (Model Walk Link)

lemma convert (y : Nonlinear g) (x : Nonlinear f) (w : start g=finish f)
    (s : Record f t q a) (v : Record g t r b) :
    Link (chart f) (chart g) (arg f q a) (arg g r b) := by
  let P := invLine (axis f)
  have h : (start (chart g)).comp (axis g)=start g := by
    simp only [start,chart,mul_comp,pow_comp,comp_assoc,(inverse y.axis_degree).2.1,comp_X]
  refine ⟨(axis g).comp P,?_,?_⟩
  · rw [←comp_assoc,h,w]
    simp only [finish,chart,P,sub_comp,mul_comp,add_comp,pow_comp,one_comp]
  change eval (arg f q a:ℚ) ((axis g).comp (invLine (axis f)))=_
  rw [eval_comp,x.undo s]
  exact axis_value v

def points (Z : ℕ → Frame) (Q₀ A₀ : ℕ → ℕ) (i : ℕ) := arg (Z i) (Q₀ i) (A₀ i)

def charts (Z : ℕ → Frame) (i : ℕ) := chart (Z i)

theorem walk (n : 3≤ N) (w : Follows N K f Z Q₀ A₀)
    (s : ∀ i≤ K,Nonlinear (Z i)) : Walk (charts Z) (points Z Q₀ A₀) K := by
  have v (i) (j : i≤ K) : Record (charts Z i) (points Z Q₀ A₀ i) (Q₀ i) (A₀ i) :=
    (s i j).record (w.fits i j)
  refine ⟨fun i j => (s i j).model,?_,?_,?_,?_⟩
  · intro i j
    unfold points arg
    split <;> [exact (w.run.row i j).primeQ;exact (w.run.row i j).primeA]
  · intro i j
    rw [(v i j).2]
    exact_mod_cast n.trans (w.run.row i j).lowA.le
  · intro i j e g u y
    apply w.run.fresh e g
    rw [←(v i e).pick_eq,←(v j g).pick_eq,u,y]
  intro i j
  exact convert (s _ j) (s i j.le) (w.path.step i j) (w.fits i j.le) (w.fits _ j)

#print axioms convert
#print axioms walk
end
end SigmaRigidPaths

/-! In weighted degree four the quadratic charts never recur, even with gaps. In weighted degree five each adjacent pair includes a cubic cofactor chart. -/

namespace SigmaRigidPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaContinuation

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ}

open SigmaTurning (Before Cubic Walk)

structure Rigid (K : ℕ) (Z : ℕ → Frame) : Prop where
  nonlinear : ∀ i≤ K,Nonlinear (Z i)
  types : (total (Z 0)=4 ∧ ∀ i j,i< j → j≤ K → Before (charts Z i).2 (charts Z j).2) ∨
    (total (Z 0)=5 ∧ ∀ i< K,Cubic (charts Z i) ∨ Cubic (charts Z (i+1)))

lemma Rigid.distinct (s : Rigid K Z) (e : total (Z 0)=4) (l : i< j) (v : j≤ K) :
    charts Z i≠charts Z j := by
  rcases s.types with ⟨_,m⟩|⟨y,_⟩
  · have k := m i j l v
    intro a
    rw [a] at k
    exact k.irrefl
  omega

theorem Follows.rigid (w : Follows N K f Z Q₀ A₀) (n : 23≤ N) (u : 3≤ K)
    (x : f.1=X ∨ f.2=X) (b : total f≤5) :
    Rigid K Z ∧ Walk (charts Z) (points Z Q₀ A₀) K := by
  have s (i) (j : i≤ K) := w.nonlinear (by omega) u x b j
  have v := walk (by omega) w s
  refine ⟨⟨s,?_⟩,v⟩
  have h : total (charts Z 0)=total (Z 0) := (s 0 (Nat.zero_le _)).chart_degree
  rcases (v.model 0 (Nat.zero_le _)).positive.2.2 with l|l
  · exact .inl ⟨h.symm.trans l,fun _ _ a j => v.rises l a j⟩
  right
  refine ⟨h.symm.trans l,?_⟩
  intro i j
  have r := w.run.row _ j.le
  have m : SigmaThreeMin.Row N (Q₀ i) (A₀ i) :=
    ⟨r.primeQ,r.primeA,r.lowQ,r.lowA,r.size⟩
  have d : N≤ points Z Q₀ A₀ i := by
    unfold points arg
    split <;> [exact r.lowQ.le; exact r.lowA.le]
  have c : Record (charts Z i) (points Z Q₀ A₀ i) (Q₀ i) (A₀ i) :=
    (s i j.le).record (w.fits _ j.le)
  apply (v.step _ j).cubic (v.model _ j.le) (v.model _ j) ((v.degree j.le).symm.trans l) (n.trans d)
  · rw [c.1]
    exact_mod_cast r.primeQ.pos
  rw [c.1]
  exact_mod_cast m.base.trans (Nat.pow_le_pow_left d 2)

#print axioms Rigid.distinct
#print axioms Follows.rigid
end
end SigmaRigidPaths

/-! A single graph visit lifts the entire remaining segment to one of the rigid polynomial paths. The signed parameter changes of its charts do not require any integrality assumption. -/

namespace SigmaRigidPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaContinuation

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ}

open SigmaAtlas (Graph)
open SigmaTurning (Walk)

def Matches (N K : ℕ) (Z : ℕ → Frame) (Q₀ A₀ : ℕ → ℕ) :=
  Follows N K (Z 0) Z Q₀ A₀ ∧ Rigid K Z ∧ Walk (charts Z) (points Z Q₀ A₀) K

def Seen (N K : ℕ) (L : Finset (ℕ → Frame)) (Q₀ A₀ : ℕ → ℕ) :=
  ∃ Z∈L,Matches N K Z Q₀ A₀

def GraphBound (N K h : ℕ) :=
  ∀ f : Frame,Graph f →
  ∃ L : Finset (ℕ → Frame),∃ J : Finset (ℕ × ℕ),L.card^(6*h)≤ N ∧ J.card^8≤ N^7 ∧
    ∀ Q₀ A₀,Run N K Q₀ A₀ →
      Record f (min (Q₀ 0) (A₀ 0)) (Q₀ 0) (A₀ 0) → (Q₀ 0,A₀ 0)∉J →
      ∃ Z∈L,Z 0=f ∧ Matches N K Z Q₀ A₀

lemma graph_degree (u : Graph f) : (f.1=X ∨ f.2=X) ∧ total f≤5 := by
  unfold total
  rcases u with ⟨e,d⟩|⟨e,d⟩
  · exact ⟨.inl e,by rw [e,natDegree_X];omega⟩
  exact ⟨.inr e,by rw [e,natDegree_X];omega⟩

theorem graphs (K h : ℕ) (u : 3≤ K) (p : 5≤ h) : ∀ᶠ N : ℕ in atTop,GraphBound N K h := by
  cases K with
  | zero => omega
  | succ K =>
    filter_upwards [active_list K h p,eventually_ge_atTop 23] with N g n
    intro f a
    obtain ⟨x,d⟩ := graph_degree a
    obtain ⟨L,J,b,c,j⟩ := g f x d
    refine ⟨L,J,b,c,?_⟩
    intro Q A r e t
    obtain ⟨Z,m,l⟩ := j _ _ r e t
    exact ⟨Z,m,l.begin_at,by rw [l.begin_at];exact l,l.rigid n u x d⟩

lemma Matches.initial (m : Matches N K Z Q₀ A₀) (g : Graph (Z 0)) :
    SigmaTurning.Model (Z 0) := by
  have w := m.2.1.nonlinear 0 (Nat.zero_le _)
  unfold Nonlinear at w
  rcases g with ⟨x,_⟩|⟨x,_⟩
  · rw [x,natDegree_X] at w
    exact .inl ⟨x,by omega⟩
  rw [x,natDegree_X] at w
  exact .inr ⟨x,by omega⟩

#print axioms graph_degree
#print axioms graphs
#print axioms Matches.initial
end
end SigmaRigidPaths

/-! Union bounds for the graphs produced by one moving equation. The same lists work for every admissible realization. -/

namespace SigmaRigidPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaContinuation

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ}

open SigmaAtlas (Graph OnGraph)

lemma pieces {A : Finset Frame} (w : GraphBound N K h) (p : 5≤ h)
    (r : Scale B N) (y : A.card^(6*h)≤ N) (g : ∀ f∈A,Graph f) :
    ∃ L : Finset (ℕ → Frame),∃ J : Finset (ℕ × ℕ),L.card^(3*h)≤ N ∧
    J.card≤ A.card*B^23 ∧ ∀ Q₀ A₀,Run N K Q₀ A₀ → OnGraph A (Q₀ 0) (A₀ 0) →
      (Q₀ 0,A₀ 0)∉J → Seen N K L Q₀ A₀ := by
  choose! F D a b c using fun f e => w f (g f e)
  refine ⟨A.biUnion F,A.biUnion D,?_,?_,?_⟩
  · rcases A.eq_empty_or_nonempty with z|z
    · simp [z,show 3*h≠0 by omega]
    obtain ⟨f,j,l⟩ := exists_max_image A (fun f => (F f).card) z
    have t := Nat.pow_le_pow_left (card_biUnion_le_card_mul A F _ l) (6*h)
    rw [mul_pow] at t
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (Nat.zero_le _)
    rw [←pow_mul,show 3*h*2=6*h by omega,sq N]
    exact t.trans (Nat.mul_le_mul y (a f j))
  · apply card_biUnion_le_card_mul
    intro f e
    apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ)≠0) (Nat.zero_le _)
    apply ((b f e).trans (Nat.pow_le_pow_left r.upper 7)).trans
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by have := r.pos;omega) (by decide)
  rintro Q A h ⟨f,z,t⟩ d
  obtain ⟨Z,m,_,v⟩ := c f z Q A h t (fun i => d (mem_biUnion.mpr ⟨f,z,i⟩))
  exact ⟨Z,mem_biUnion.mpr ⟨f,z,m⟩,v⟩

#print axioms pieces
end
end SigmaRigidPaths

/-! Perform the moving plane curve decomposition independently at every member of a common family. Only the row in question has to lie on an equation. -/

namespace SigmaRigidPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaContinuation

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ}

open SigmaAtlas (Graph OnGraph Bidegree ZeroAt)
variable {D : Finset (Polynomial (ℤ[X]))}

def OnAny (D : Finset (Polynomial (ℤ[X]))) (q a : ℕ) :=
  ∃ Y∈D,ZeroAt Y q a

def Decompose (B N n : ℕ) :=
  ∀ D : Finset (Polynomial (ℤ[X])),(∀ Y∈D,Bidegree n Y) →
  ∃ V : Finset ℕ,∃ A : Finset Frame,∃ J : Finset (ℕ × ℕ),
    V.card≤ D.card*(2*n) ∧ A.card≤ D.card*(2*n) ∧ (∀ f∈A,Graph f) ∧
    J.card≤ D.card*(2*B^23) ∧ ∀ q a,Row N q a → OnAny D q a →
      (q,a)∉J → min q a∈V ∨ OnGraph A q a

lemma equations (n : ℕ) : ∀ᶠ B : ℕ in atTop,∀ N,Scale B N → Decompose B N n := by
  filter_upwards [SigmaAtlas.display n] with B h
  intro N s D u
  have e (Y) (j : Y∈D) : SigmaAtlas.Display B n (SigmaAtlas.box N Y) :=
    h N s _ (fun _ m => (mem_filter.mp m).2.1)
      ((u _ j).curve (fun _ m => (mem_filter.mp m).2.2))
  unfold SigmaAtlas.Display at e
  choose! V A J v a g c f using e
  refine ⟨D.biUnion V,D.biUnion A,D.biUnion J,card_biUnion_le_card_mul _ _ _ v,
    card_biUnion_le_card_mul _ _ _ a,?_,card_biUnion_le_card_mul _ _ _ c,?_⟩
  · intro P m
    obtain ⟨Y,k,l⟩ := mem_biUnion.mp m
    exact g _ k _ l
  rintro q a r ⟨Y,k,j⟩ w
  rcases f Y k _ (SigmaAtlas.in_box r j) with t|t|⟨P,l,b⟩
  · exact (w (mem_biUnion.mpr ⟨Y,k,t⟩)).elim
  · exact .inl (mem_biUnion.mpr ⟨Y,k,t⟩)
  exact .inr ⟨P,mem_biUnion.mpr ⟨Y,k,l⟩,b⟩

#print axioms equations
end
end SigmaRigidPaths

/-! Keep the stronger triple count before the final union. This permits the three marked rows to choose their equations separately. -/

namespace SigmaRigidPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaContinuation

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ}

open SigmaAtlas (Residues)

def Triples (N B : ℕ) := ∀ V : Finset ℕ,∃ S : Finset (ℕ × ℕ),S.card≤ V.card^3*B ∧
    ∀ k Q₀ A₀,2≤ k → Run N k Q₀ A₀ → Residues Q₀ →
    (∀ i≤2,min (Q₀ i) (A₀ i)∈V) → (Q₀ 0,A₀ 0)∈S

lemma triples : ∀ᶠ N : ℕ in atTop,∀ B : ℕ,Scale B N → Triples N B := by
  obtain ⟨M,d⟩ := SigmaThreeMin.list_bound 25 (by decide)
  filter_upwards [eventually_ge_atTop M] with N n
  intro B u V
  choose S c f using d N n
  let F := V ×ˢ V ×ˢ V
  refine ⟨F.biUnion (fun z => S z.1 z.2.1 z.2.2),?_,?_⟩
  · have v : V.card^3=F.card := by simp [F,card_product];ring
    rw [v]
    apply card_biUnion_le_card_mul
    intro z _
    have h : (S z.1 z.2.1 z.2.2).card≤ B :=
      (Nat.pow_le_pow_iff_left (by decide : 25≠0)).mp ((c _ _ _).trans u.upper)
    exact h
  intro k Q₀ A₀ l g r t
  have a := g.row 0 (by omega)
  have b := g.row 1 (by omega)
  have e := g.row 2 l
  let m (i : ℕ) := min (Q₀ i) (A₀ i)
  exact mem_biUnion.mpr ⟨(m 0,m 1,m 2),mem_product.mpr
    ⟨t 0 (by decide),mem_product.mpr ⟨t 1 (by decide),t 2 le_rfl⟩⟩,
    f _ _ _ _ _ _ _ _ _ a.primeQ a.primeA b.primeQ b.primeA e.primeQ e.primeA
      a.lowQ a.lowA b.lowQ b.lowA e.lowQ e.lowA a.size b.size e.size r.1 r.2
      (g.step 0 (by omega)) (g.step 1 (by omega)) rfl rfl rfl⟩

#print axioms triples
end
end SigmaRigidPaths

/-! For a common family of at most N to the power 1/(12h) equations, the union over triples and the ordinary losses still give a power saving. -/

namespace SigmaRigidPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaContinuation

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ}

def cost (n : ℕ) := 2+2*n

lemma fit (p : 5≤ h) (s : Scale B N) (u : (2*cost n)^12≤ B)
    (v : (cost n)^(12*h)≤ N) (d : k^(12*h)≤ N) :
    (k*cost n)^(6*h)≤ N ∧ (2*(k*cost n))^12≤ B^6 := by
  have e : 0< B := by have := s.pos;omega
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (Nat.zero_le _)
    rw [←pow_mul,show 6*h*2=12*h by omega,mul_pow,sq N]
    exact Nat.mul_le_mul d v
  have l : k^12≤ B^5 := by
    apply le_of_pow_le_pow_left₀ (show h≠0 by omega) (Nat.zero_le _)
    rw [←pow_mul,←pow_mul]
    exact (d.trans s.upper).trans (Nat.pow_le_pow_right e (by omega))
  rw [mul_left_comm,mul_pow]
  exact (Nat.mul_le_mul l u).trans_eq (pow_succ _ 5).symm

set_option exponentiation.threshold 1400 in
lemma saving (s : Scale B N) (c : (2*M)^12≤ B^6) (l : j≤ M*B^23+M^3*B) :
    j^48≤ N^47 := by
  have e : 0< B := by have := s.pos;omega
  have m : M≤ B := by
    apply le_of_pow_le_pow_left₀ (by decide : (12:ℕ)≠0) (Nat.zero_le _)
    exact (Nat.pow_le_pow_left (show M≤2*M by omega) _).trans
      (c.trans (Nat.pow_le_pow_right e (by decide)))
  have z : M^3*B≤ M*B^23 := by
    rw [pow_succ' M 2,mul_assoc]
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left m 2)).trans
    rw [←pow_succ]
    exact Nat.pow_le_pow_right e (by decide)
  have w : j≤2*M*B^23 := by rw [mul_assoc];omega
  have x : (2*M)^48≤ B^24 := by
    rw [show 48=12*4 by rfl,pow_mul]
    exact (Nat.pow_le_pow_left c 4).trans_eq (pow_mul B 6 4).symm
  apply (Nat.pow_le_pow_left w _).trans
  rw [mul_pow,←pow_mul]
  apply (Nat.mul_le_mul_right _ x).trans
  rw [←pow_add,show 24+23*48=24*47 by rfl,pow_mul]
  exact Nat.pow_le_pow_left s.lower _

#print axioms fit
#print axioms saving
end
end SigmaRigidPaths

/-! Two common lists suffice. One marked row gives a rigid path except on the short lists of pairs or minima. With three marked rows the list of minima can be eliminated entirely. -/

namespace SigmaRigidPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaContinuation

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ}

open SigmaAtlas (Bidegree Residues)
variable {D : Finset (Polynomial (ℤ[X]))}

def Single (N K : ℕ) (D : Finset (Polynomial (ℤ[X]))) (V : Finset ℕ)
    (J : Finset (ℕ × ℕ)) (L : Finset (ℕ → Frame)) :=
  ∀ Q₀ A₀,Run N K Q₀ A₀ → OnAny D (Q₀ 0) (A₀ 0) →
    (Q₀ 0,A₀ 0)∈J ∨ min (Q₀ 0) (A₀ 0)∈V ∨ Seen N K L Q₀ A₀

def Three (N K : ℕ) (D : Finset (Polynomial (ℤ[X]))) (J : Finset (ℕ × ℕ))
    (L : Finset (ℕ → Frame)) :=
  ∀ Q₀ A₀,Run N (K+2) Q₀ A₀ → Residues Q₀ → (∀ i≤2,OnAny D (Q₀ i) (A₀ i)) →
    ∃ i≤2,(Q₀ i,A₀ i)∈J ∨ Seen N K L (fun j => Q₀ (i+j)) (fun j => A₀ (i+j))

theorem family (K h n : ℕ) (u : 3≤ K) (p : 5≤ h) :
    ∀ᶠ N : ℕ in atTop,∀ D : Finset (Polynomial (ℤ[X])),
    D.card^(12*h)≤ N → (∀ Y∈D,Bidegree n Y) →
    ∃ V : Finset ℕ,∃ J : Finset (ℕ × ℕ),∃ L : Finset (ℕ → Frame),
      V.card≤ D.card*(2*n) ∧ J.card^48≤ N^47 ∧ L.card^(3*h)≤ N ∧
      Single N K D V J L ∧ Three N K D J L := by
  obtain ⟨b,y⟩ := eventually_atTop.mp (equations n)
  filter_upwards [SigmaTurning.scales (max b ((2*cost n)^12)),triples,graphs K h u p,
    eventually_ge_atTop ((cost n)^(12*h))] with N r t g w
  obtain ⟨B,j,s⟩ := r
  obtain ⟨z,e⟩ := max_le_iff.mp j
  intro D d m
  obtain ⟨a,c⟩ := fit p s e w d
  obtain ⟨V,A,E,v,o,i,l,k⟩ := y B z N s D m
  have h' : D.card*(2*n)≤ D.card*cost n := Nat.mul_le_mul_left _ (by unfold cost;omega)
  obtain ⟨L,F,x,f,q⟩ := pieces g p s ((Nat.pow_le_pow_left (o.trans h') _).trans a) i
  obtain ⟨T,b',r'⟩ := t B s V
  let J := E∪F∪T
  have short : J.card^48≤ N^47 := by
    apply saving s c
    apply (card_union_le _ _).trans
    apply Nat.add_le_add _ (b'.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (v.trans h') 3)))
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add l (f.trans (Nat.mul_le_mul_right _ o))).trans
    rw [cost,mul_add,add_mul,mul_assoc D.card 2]
  have one : Single N K D V J L := by
    intro Q A r h
    by_cases j : (Q 0,A 0)∈J
    · exact .inl j
    right
    rcases k _ _ (r.row 0 (Nat.zero_le _)) h
      (fun t => j (mem_union_left _ (mem_union_left _ t))) with b|b
    · exact .inl b
    exact .inr (q Q A r b (fun t => j (mem_union_left _ (mem_union_right _ t))))
  refine ⟨V,J,L,v,short,x,one,?_⟩
  intro Q A r h e
  by_cases b : ∀ j≤2,min (Q j) (A j)∈V
  · exact ⟨0,by decide,.inl (mem_union_right _ (r' _ _ _ (by omega) r h b))⟩
  push Not at b
  obtain ⟨j',l',a'⟩ := b
  have f' := one _ _ (r.part (show j'+K≤ K+2 by omega)) (by simpa using e _ l')
  simp only [Nat.add_zero] at f'
  exact ⟨j',l',f'.imp_right (fun y => y.resolve_left a')⟩

#print axioms family
end
end SigmaRigidPaths
