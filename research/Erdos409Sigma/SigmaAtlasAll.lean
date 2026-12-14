import SigmaTurningAll
import SigmaThreeMinAll

/-! Multiplying by a common denominator gives a polynomial over the integers. Choose the least positive such multiplier. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}


def Clears (P : ℚ[X]) (d : ℕ) (G : ℤ[X]) : Prop :=
  G.map (Int.castRingHom ℚ) = C (d:ℚ)*P

lemma denominator (P : ℚ[X]) : ∃ d : ℕ,0< d ∧ ∃ G,Clears P d G := by
  let J := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
  obtain ⟨b,h,k⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  have w : b ≠ (0:ℤ) := nonZeroDivisors.ne_zero h
  have z : J.map (Int.castRingHom ℚ)=C (b:ℚ)*P := by
    change J.map (algebraMap ℤ ℚ)=_
    rw [show J.map _ = b • P from k, zsmul_eq_mul]
    simp
  have p : 0< b*b := mul_self_pos.mpr w
  refine ⟨(b*b).toNat,by omega,C b*J,?_⟩
  unfold Clears
  rw [Polynomial.map_mul, map_C,z,← mul_assoc,← map_mul]
  congr 2
  change (b:ℚ)*b = _
  exact_mod_cast (Int.toNat_of_nonneg p.le).symm

lemma least (P : ℚ[X]) : ∃ d : ℕ,∃ G,0< d ∧ Clears P d G ∧
    ∀ e : ℕ,0< e → ∀ H,Clears P e H → d≤ e := by
  have h := denominator P
  obtain ⟨u,G,v⟩ := Nat.find_spec h
  exact ⟨_,G,u,v,fun e w H a => Nat.find_min' h ⟨w,H,a⟩⟩

#print axioms denominator
#print axioms least
end
end SigmaAtlas

/-! A prime dividing the least denominator cannot annihilate the whole numerator. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}


lemma primitive (P : ℚ[X]) (hp : Nat.Prime p) : ∃ d : ℕ, ∃ G, Clears P d G ∧
    (p ∣ d → G.map (Int.castRingHom (ZMod p)) ≠ 0) := by
  obtain ⟨d,G,h,z,minimal⟩ := least P
  refine ⟨d,G,z,?_⟩
  rintro ⟨e,rfl⟩ g
  have cg : C (p:ℤ) ∣ G := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change Int.castRingHom (ZMod p) _=_
    rw [← coeff_map,g,coeff_zero]
  obtain ⟨H,rfl⟩ := cg
  have he : 0< e := Nat.pos_of_ne_zero fun a => by simp [a] at h
  have hx : Clears P e H := by
    unfold Clears at *
    rw [Polynomial.map_mul,map_C] at z
    change C ((p:ℤ):ℚ)*_=_ at z
    push_cast at z
    rw [map_mul,mul_assoc] at z
    exact mul_left_cancel₀ (by simpa using (show (p:ℚ)≠0 by exact_mod_cast hp.ne_zero)) z
  exact (not_lt_of_ge (minimal e he H hx)) (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt he)

#print axioms primitive
end
end SigmaAtlas

/-! After clearing only the second factor, a product with a factor of positive degree modulo p cannot reduce to the denominator identically. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}


def reduced (p d : ℕ) (H G : ℤ[X]) : (ZMod p)[X] :=
  H.map (Int.castRingHom (ZMod p))*G.map (Int.castRingHom (ZMod p))-C (d:ZMod p)

lemma reduced_ne (hp : Nat.Prime p)
    (h : 0 < (H.map (Int.castRingHom (ZMod p))).natDegree)
    (g : p ∣ d → G.map (Int.castRingHom (ZMod p)) ≠ 0) : reduced p d H G ≠ 0 := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  unfold reduced
  rw [sub_ne_zero]
  intro w
  by_cases z : G.map (Int.castRingHom (ZMod p)) = 0
  · rw [z,mul_zero,eq_comm,C_eq_zero,ZMod.natCast_eq_zero_iff] at w
    exact g w z
  have b : H.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro k
    simp [k] at h
  have a := congrArg natDegree w
  rw [natDegree_mul b z,natDegree_C] at a
  omega

lemma reduced_deg (u : Clears P d G) :
    (reduced p d H G).natDegree ≤ H.natDegree+P.natDegree := by
  have e : G.natDegree ≤ P.natDegree := by
    rw [← natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) (by exact Int.cast_injective) G,u]
    simpa using natDegree_mul_le (p:=C (d:ℚ)) (q:=P)
  unfold reduced
  refine natDegree_sub_le _ _ |>.trans (max_le ?_ (by simp))
  exact natDegree_mul_le.trans (Nat.add_le_add natDegree_map_le (natDegree_map_le.trans e))

#print axioms reduced_ne
#print axioms reduced_deg
end
end SigmaAtlas

/-! Evaluation after reduction gives a root for any input whose output is divisible by the specified prime. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}


lemma reduced_eval (u : Clears P d G)
    (v : ((H.eval (t:ℤ) : ℤ) : ℚ)*P.eval (t:ℚ)=(s:ℚ)+1)
    (w : p ∣ s) : (reduced p d H G).eval (t:ZMod p)=0 := by
  have b : ((G.eval (t:ℤ) : ℤ):ℚ)=(d:ℚ)*P.eval (t:ℚ) := by
    have m := eval_map_apply (p:=G) (Int.castRingHom ℚ) (t:ℤ)
    rw [u,eval_mul,eval_C] at m
    simpa using m.symm
  have c : H.eval (t:ℤ)*G.eval (t:ℤ)=(d:ℤ)*((s:ℤ)+1) := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [b,mul_left_comm,v]
  have l (F : ℤ[X]) : (F.map (Int.castRingHom (ZMod p))).eval (t:ZMod p)=
      ((F.eval (t:ℤ) : ℤ) : ZMod p) := by
    simp
  rw [reduced,eval_sub,eval_C,eval_mul,l,l,← Int.cast_mul,c]
  simp [(ZMod.natCast_eq_zero_iff s p).mpr w]

lemma root_list {p : ℕ} [Fact (Nat.Prime p)] {F : (ZMod p)[X]} (hf : F≠0)
    (h : B^24≤ p) :
    ∃ S : Finset ℕ,S.card≤ F.natDegree*(B^18+1) ∧
    ∀ t : ℕ,t≤ B^42 → F.eval (t:ZMod p)=0 → t∈S := by
  let S := F.roots.toFinset ×ˢ range (B^18+1)
  refine ⟨S.image (fun z => z.1.val+p*z.2),card_image_le.trans ?_,?_⟩
  · unfold S
    rw [card_product,card_range]
    exact Nat.mul_le_mul_right _ (Multiset.toFinset_card_le _ |>.trans (card_roots' _))
  intro t ht e
  have a : t/p ≤ B^18 := Nat.div_le_of_le_mul
    (ht.trans ((pow_add B 24 18).le.trans (Nat.mul_le_mul_right _ h)))
  exact mem_image.mpr ⟨((t:ZMod p),t/p),mem_product.mpr
    ⟨Multiset.mem_toFinset.mpr ((mem_roots hf).mpr e),mem_range.mpr (Nat.lt_succ_of_le a)⟩,
    by simp only [ZMod.val_natCast,Nat.mod_add_div]⟩

#print axioms reduced_eval
#print axioms root_list
end
end SigmaAtlas

/-! A divisibility sieve with no height restriction on the rational factor. The input list depends on the prime and the two factors, and works for every divisible output. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}


lemma sieve (h : Scale B N) (hp : Nat.Prime p) (l : N< p)
    (a : 0 < (H.map (Int.castRingHom (ZMod p))).natDegree)
    (b : H.natDegree + P.natDegree ≤ 6) :
    ∃ S : Finset ℕ, S.card≤6*(B^18+1) ∧
    ∀ t : ℕ,t≤ B^42 → ∀ s : ℕ,p ∣ s →
    ((H.eval (t:ℤ):ℤ):ℚ)*P.eval (t:ℚ)=(s:ℚ)+1 → t∈S := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨d,G,u,g⟩ := primitive P hp
  have w := reduced_ne hp a g
  obtain ⟨S,y,j⟩ := root_list w (h.lower.trans l.le)
  exact ⟨S,y.trans (Nat.mul_le_mul_right _ ((reduced_deg u).trans b)),
    fun t m s v e => j t m (reduced_eval u e v)⟩

lemma cheap (h : Scale B N) : 6*(B^18+1)≤ B^23 := by
  have x := h.pos
  have l : 1≤ B^18 := Nat.one_le_pow 18 B (by omega)
  have r : 12≤ B^5 := (show 12≤2^5 by decide).trans (Nat.pow_le_pow_left x 5)
  rw [show 23=5+18 by rfl,pow_add]
  exact le_trans (by omega : 6*(B^18+1)≤12*B^18) (Nat.mul_le_mul_right _ r)

lemma phi_degree {A : Type} [CommRing A] [Nontrivial A] :
    (X^2+X+1 : A[X]).natDegree=2 := by
  have b : (X : A[X]).natDegree < (X^2 : A[X]).natDegree := by simp
  have a := natDegree_add_eq_left_of_natDegree_lt b
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [a];simp),a]
  simp

lemma phi_bound (P : ℚ[X]) (a : P.natDegree≤2) :
    (P^2+P+1).natDegree ≤ 4 := by
  apply natDegree_add_le_of_degree_le _ (by simp)
  apply natDegree_add_le_of_degree_le _ (by omega)
  rw [natDegree_pow]
  omega

#print axioms sieve
#print axioms cheap
#print axioms phi_degree
#print axioms phi_bound
end
end SigmaAtlas

/-! A graph may have a constant, linear or higher degree coordinate. Prescribing a prime factor of the next state leaves at most six residue classes for the input parameter. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}


def Graph (f : Frame) : Prop :=
  (f.1=X ∧ f.2.natDegree≤3) ∨ (f.2=X ∧ f.1.natDegree≤2)

lemma graph_sieve (h : Scale B N) (u : Nat.Prime p) (l : N< p)
    (v : Graph f) :
    ∃ S : Finset (ℕ × ℕ),S.card≤6*(B^18+1) ∧
      ∀ t : ℕ,t≤ B^42 → ∀ q a,Record f t q a →
      ∀ s : ℕ,p∣s → s+1=(a+1)*(q^2+q+1) → (q,a)∈S := by
  let : Fact (Nat.Prime p) := ⟨u⟩
  rcases v with ⟨z,m⟩|⟨z,m⟩
  · have o := sieve (P:=f.2+1) (H:=X^2+X+1) h u l
      (by simp only [Polynomial.map_add,Polynomial.map_pow,map_X,Polynomial.map_one,phi_degree];decide)
      (by
        have j := natDegree_add_le f.2 1
        rw [natDegree_one] at j
        rw [phi_degree]
        omega)
    obtain ⟨T,c,d⟩ := o
    refine ⟨T.image (pick f),card_image_le.trans c,?_⟩
    intro t ht q a w s hs e
    refine mem_image.mpr ⟨t,d t ht s hs ?_,w.pick_eq⟩
    have y := w.1
    rw [z,eval_X] at y
    simp only [eval_add,eval_X,eval_pow,eval_one,w.2]
    push_cast
    rw [y,mul_comm]
    exact_mod_cast e.symm
  have xone {A : Type} [CommRing A] [Nontrivial A] : (X+1 : A[X]).natDegree=1 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp),natDegree_X]
  have o := sieve (P:=f.1^2+f.1+1) (H:=X+1) h u l
    (by simp only [Polynomial.map_add,map_X,Polynomial.map_one,xone];decide)
    (by
      have j := phi_bound _ m
      rw [xone]
      omega)
  obtain ⟨T,c,d⟩ := o
  refine ⟨T.image (pick f),card_image_le.trans c,?_⟩
  intro t ht q a w s hs e
  refine mem_image.mpr ⟨t,d t ht s hs ?_,w.pick_eq⟩
  have y := w.2
  rw [z,eval_X] at y
  simp only [eval_add,eval_X,eval_pow,eval_one,w.1]
  push_cast
  rw [y]
  exact_mod_cast e.symm

#print axioms graph_sieve
end
end SigmaAtlas

/-! Put the smaller prime first on each side of the diagonal. In the reversed ordering the base fits the shorter second side. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}

variable {A D : Finset Frame} {V W : Finset ℕ} {z : ℕ × ℕ}
variable {Q₀ A₀ : ℕ → ℕ}
open SigmaMoving

def OnGraph (A : Finset Frame) (q a : ℕ) :=
  ∃ f∈A,Record f (min q a) q a

def Vertical (V : Finset ℕ) (q a : ℕ) := q∈V ∨ a∈V

def Display (B n : ℕ) (T : Finset (ℕ × ℕ)) :=
  ∃ V : Finset ℕ, ∃ A : Finset Frame, ∃ E : Finset (ℕ × ℕ),
    V.card≤2*n ∧ A.card≤2*n ∧ (∀ f∈A,Graph f) ∧ E.card≤2*B^23 ∧
    ∀ z∈T,z∈E ∨ min z.1 z.2∈V ∨ OnGraph A z.1 z.2

lemma curve_swap (g : OnCurve n T) : OnCurve n (T.image Prod.swap) := by
  obtain ⟨a,d,w⟩ := g
  refine ⟨fun j => a j.swap,?_,?_⟩
  · intro h
    exact d (funext fun i => congrFun h i.swap)
  intro y h
  obtain ⟨x,u,rfl⟩ := mem_image.mp h
  have e := w x u
  rw [value_eq] at e ⊢
  rw [←e,←Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n))
    (fun i => monoValue x i*a i)]
  exact sum_congr rfl (fun i _ => by simp [monoValue,mul_comm])

lemma restrict_curve (g : OnCurve n T) (a : U⊆T) : OnCurve n U := by
  obtain ⟨c,b,e⟩ := g
  exact ⟨c,b,fun z h => e z (a h)⟩

lemma short_box (u : Scale B N) (h : Row N q a) (w : a≤ q) : Sizes B 50 (a,q) := by
  have y : SigmaThreeMin.Row N q a :=
    ⟨h.primeQ,h.primeA,h.lowQ,h.lowA,h.size⟩
  exact ⟨by simpa [min_eq_right w] using u.short h,
    y.base.trans ((Nat.pow_le_pow_left u.upper 2).trans_eq (pow_mul B 25 2).symm)⟩

#print axioms curve_swap
#print axioms restrict_curve
#print axioms short_box
end
end SigmaAtlas

/-! Uniformly cover every possible row on the given equation. Both the vertical set and the graph set have at most twice the degree parameter many members. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}

variable {A D : Finset Frame} {V W : Finset ℕ} {z : ℕ × ℕ}
variable {Q₀ A₀ : ℕ → ℕ}
open SigmaMoving

theorem display (n : ℕ) : ∀ᶠ B : ℕ in atTop,∀ N : ℕ,Scale B N →
    ∀ T : Finset (ℕ × ℕ),(∀ z∈T,Row N z.1 z.2) → OnCurve n T → Display B n T := by
  filter_upwards [cubics n,parabolas n] with B h k
  intro N u T t r
  let U := T.filter (fun z => z.1≤ z.2)
  let W := T.filter (fun z => z.2≤ z.1)
  have x : ∀ z∈U,Sizes B 75 z := by
    intro z e
    obtain ⟨a,b⟩ := mem_filter.mp e
    exact ⟨by simpa [min_eq_left b] using u.short (t z a),(u.long (t z a)).2⟩
  have y : ∀ z∈W.image Prod.swap,Sizes B 50 z := by
    intro z e
    obtain ⟨v,i,rfl⟩ := mem_image.mp e
    obtain ⟨a,b⟩ := mem_filter.mp i
    exact short_box u (t v a) b
  obtain ⟨V,F,S,p,q,c,d,e⟩ := h U x (restrict_curve r (filter_subset _ _))
  obtain ⟨V',F',S',p',q',c',d',e'⟩ := k _ y (curve_swap (restrict_curve r (filter_subset _ _)))
  let A : Finset Frame := F.image (fun P => (X,P))
  let D : Finset Frame := F'.image (fun P => (P,X))
  refine ⟨V ∪ V',A ∪ D,S ∪ S'.image Prod.swap,?_,?_,?_,?_,?_⟩
  · exact (card_union_le _ _).trans (by omega)
  · have j : A.card≤ n := card_image_le.trans q
    have l : D.card≤ n := card_image_le.trans q'
    exact (card_union_le _ _).trans (by omega)
  · intro f j
    rcases mem_union.mp j with j|j
    · obtain ⟨P,w,rfl⟩ := mem_image.mp j
      exact .inl ⟨rfl,Nat.le_of_lt_succ (c _ w)⟩
    obtain ⟨P,w,rfl⟩ := mem_image.mp j
    exact .inr ⟨rfl,Nat.le_of_lt_succ (c' _ w)⟩
  · have i : (S'.image Prod.swap).card≤ B^23 := card_image_le.trans d'
    exact (card_union_le _ _).trans (by omega)
  intro z j
  rcases le_total z.1 z.2 with l|l
  · rw [min_eq_left l]
    rcases e z (mem_filter.mpr ⟨j,l⟩) with (o|⟨P,w,g⟩)|o
    · exact .inr (.inl (mem_union_left _ o))
    · exact .inr (.inr ⟨(X,P),mem_union_left _ (mem_image_of_mem _ w),
        by rw [min_eq_left l];exact ⟨eval_X,g⟩⟩)
    exact .inl (mem_union_left _ o)
  rw [min_eq_right l]
  have m : z∈W := mem_filter.mpr ⟨j,l⟩
  rcases e' _ (mem_image_of_mem Prod.swap m) with (o|⟨P,w,g⟩)|o
  · exact .inr (.inl (mem_union_right _ o))
  · exact .inr (.inr ⟨(P,X),mem_union_right _ (mem_image_of_mem _ w),
      by rw [min_eq_right l];exact ⟨g,eval_X⟩⟩)
  exact .inl (mem_union_right _ (mem_image.mpr ⟨_,o,rfl⟩))

#print axioms display
end
end SigmaAtlas

/-! If the next row contains a prescribed coordinate, every earlier row with a graph description lies on one common short list of possible inputs for such an edge. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}

variable {A D : Finset Frame} {V W : Finset ℕ} {z : ℕ × ℕ}
variable {Q₀ A₀ : ℕ → ℕ}
open SigmaMoving

lemma sieve_union (u : Scale B N) (m : ∀ f∈A,Graph f) (W : Finset ℕ) :
    ∃ S : Finset (ℕ × ℕ), S.card≤ A.card*W.card*B^23 ∧
    ∀ q a r b,Row N q a → Row N r b → OnGraph A q a →
    b*r^2+1=(a+1)*(q^2+q+1) → Vertical W r b → (q,a)∈S := by
  have j : ∀ f∈A,∀ p : ℕ,p.Prime → N< p →
      ∃ S : Finset (ℕ × ℕ), S.card≤ B^23 ∧ ∀ q a,Row N q a →
      Record f (min q a) q a → ∀ s : ℕ,p∣s → s+1=(a+1)*(q^2+q+1) → (q,a)∈S := by
    intro f g p l w
    obtain ⟨S,c,d⟩ := graph_sieve u l w (m f g)
    exact ⟨S,c.trans (cheap u),fun q a h => d _ (u.short h) q a⟩
  choose! S c d using j
  let V := W.filter (fun p => p.Prime ∧ N< p)
  refine ⟨(A ×ˢ V).biUnion (fun z => S z.1 z.2),?_,?_⟩
  · have b : (A ×ˢ V).card ≤ A.card*W.card := by
      rw [card_product]
      exact Nat.mul_le_mul_left _ (card_filter_le _ _)
    apply le_trans _ (Nat.mul_le_mul_right _ b)
    apply card_biUnion_le_card_mul
    intro z h
    obtain ⟨e,k⟩ := mem_product.mp h
    obtain ⟨_,l,w⟩ := mem_filter.mp k
    exact c _ e _ l w
  rintro q a r b h t ⟨f,e,w⟩ eq y
  have o : ∃ p∈V,p∣b*r^2 := by
    rcases y with v|v
    · exact ⟨r,mem_filter.mpr ⟨v,t.primeQ,t.lowQ⟩,
        dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _⟩
    exact ⟨b,mem_filter.mpr ⟨v,t.primeA,t.lowA⟩,dvd_mul_right _ _⟩
  obtain ⟨p,i,g⟩ := o
  obtain ⟨_,l,k⟩ := mem_filter.mp i
  exact mem_biUnion.mpr ⟨(f,p),mem_product.mpr ⟨e,i⟩,d f e p l k q a h w _ g eq⟩

#print axioms sieve_union
end
end SigmaAtlas

/-! Add constant coordinates to the fixed set. Outside it both entries in each remaining frame have positive degree. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}

variable {A D : Finset Frame} {V W : Finset ℕ} {z : ℕ × ℕ}
variable {Q₀ A₀ : ℕ → ℕ}
open SigmaMoving

def atoms (V : Finset ℕ) (A : Finset Frame) :=
  V ∪ (A.image (fun f => (f.1.coeff 0).num.toNat) ∪ A.image (fun f => (f.2.coeff 0).num.toNat))

def Moving (f : Frame) : Prop :=
  Graph f ∧ 0< f.1.natDegree ∧ 0< f.2.natDegree

lemma atom_count (V : Finset ℕ) (A : Finset Frame) : (atoms V A).card≤ V.card+2*A.card := by
  unfold atoms
  apply (card_union_le _ _).trans
  rw [two_mul]
  exact Nat.add_le_add_left ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le)) _

lemma constant (e : P.eval (t:ℚ)=(a:ℚ)) (l : P.natDegree=0) :
    (P.coeff 0).num.toNat=a := by
  rw [eq_C_of_natDegree_eq_zero l,eval_C] at e
  simp [e]

lemma moving_frame (w : ¬Vertical (atoms V A) q a)
    (m : ∀ f∈A,Graph f) (e : f∈A) (g : Record f t q a) : Moving f := by
  refine ⟨m f e,Nat.pos_of_ne_zero ?_,Nat.pos_of_ne_zero ?_⟩
  · exact fun h => w (.inl (mem_union_right _ (mem_union_left _ (mem_image.mpr
      ⟨f,e,constant g.1 h⟩))))
  exact fun h => w (.inr (mem_union_right _ (mem_union_right _ (mem_image.mpr
    ⟨f,e,constant g.2 h⟩))))

lemma atom_min (e : min q a∈V) (A : Finset Frame) : Vertical (atoms V A) q a := by
  rcases le_total q a with h|h
  · rw [min_eq_left h] at e
    exact .inl (mem_union_left _ e)
  rw [min_eq_right h] at e
  exact .inr (mem_union_left _ e)

#print axioms atom_count
#print axioms constant
#print axioms moving_frame
#print axioms atom_min
end
end SigmaAtlas

/-! Three prescribed consecutive minima can be handled at the cost of at most B initial pairs per triple. Only the second and third bases require a residue condition. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}

variable {A D : Finset Frame} {V W : Finset ℕ} {z : ℕ × ℕ}
variable {Q₀ A₀ : ℕ → ℕ}
open SigmaMoving

def Residues (Q₀ : ℕ → ℕ) := Q₀ 1%3=2 ∧ Q₀ 2%3=2

def Triples (N B : ℕ) := ∀ V : Finset ℕ,∃ S : Finset (ℕ × ℕ),S.card≤ V.card^3*B^23 ∧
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
    exact h.trans (Nat.le_self_pow (by decide : 23≠0) _)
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
end SigmaAtlas

/-! Avoiding the fixed-coordinate list propagates forward. One of the first three minima is free, so from index three onwards each row has a frame with both coordinates nonconstant. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}

variable {A D : Finset Frame} {V W : Finset ℕ} {z : ℕ × ℕ}
variable {Q₀ A₀ : ℕ → ℕ}
open SigmaMoving

lemma escape (w : ∀ i< k,min (Q₀ i) (A₀ i)∈V ∨ OnGraph A (Q₀ i) (A₀ i))
    (m : ∀ f∈A,Graph f)
    (d : ¬∀ i≤2,min (Q₀ i) (A₀ i)∈V)
    (p : ∀ i< k,OnGraph A (Q₀ i) (A₀ i) → ¬Vertical (atoms V A) (Q₀ (i+1)) (A₀ (i+1))) :
    ∀ i< k,3≤ i → OnGraph (A.filter Moving) (Q₀ i) (A₀ i) := by
  push Not at d
  obtain ⟨j,l,o⟩ := d
  have b : ∀ t,j< t → t≤ k → ¬Vertical (atoms V A) (Q₀ t) (A₀ t) := by
    intro t
    induction t with
    | zero => omega
    | succ t ih =>
      intro a v
      apply p t v
      refine (w t v).resolve_left ?_
      intro y
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with e|e
      · exact o (e.symm ▸ y)
      exact ih e (by omega) (atom_min y _)
  intro i e g
  have x := b i (by omega) e.le
  obtain ⟨f,z,c⟩ := (w i e).resolve_left (fun u => x (atom_min u _))
  exact ⟨f,mem_filter.mpr ⟨z,moving_frame x m z c⟩,c⟩

#print axioms escape
end
end SigmaAtlas

/-! A short list removes all fixed-coordinate obstructions at once, including vertical lines and constant graphs. Terminal membership on the curve is unnecessary. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}

variable {A D : Finset Frame} {V W : Finset ℕ} {z : ℕ × ℕ}
variable {Q₀ A₀ : ℕ → ℕ}
open SigmaMoving

def cost (n : ℕ) := 2+2*n*(6*n)+(2*n)^3

lemma prune (h : Scale B N) (v : Triples N B) (e : Display B n T) :
    ∃ D : Finset Frame, ∃ S : Finset (ℕ × ℕ),D.card≤2*n ∧ (∀ f∈D,Moving f) ∧
    S.card≤ cost n*B^23 ∧
    ∀ k Q₀ A₀,3≤ k → Run N k Q₀ A₀ → Residues Q₀ →
    (∀ i< k,(Q₀ i,A₀ i)∈T) → (∀ i< k,(Q₀ i,A₀ i)∉S) →
    ∀ i< k,3≤ i → OnGraph D (Q₀ i) (A₀ i) := by
  obtain ⟨V,A,E,a,b,m,c,w⟩ := e
  obtain ⟨F,y,g⟩ := sieve_union h m (atoms V A)
  obtain ⟨J,x,d⟩ := v V
  refine ⟨A.filter Moving,E ∪ F ∪ J,(card_filter_le _ _).trans b,
    fun _ u => (mem_filter.mp u).2,?_,?_⟩
  · have z : (atoms V A).card≤6*n := (atom_count V A).trans (by omega)
    have l := y.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul b z))
    have t := x.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left a 3))
    have s := card_union_le E F
    apply (card_union_le _ _).trans
    rw [cost,add_mul,add_mul]
    omega
  intro k Q₀ A₀ p r o j l
  refine escape (V:=V) (fun i t =>
    (w _ (j i t)).resolve_left (fun u => l i t (mem_union_left _ (mem_union_left _ u)))) m ?_ ?_
  · exact fun h' => l 0 (by omega) (mem_union_right _ (d k _ _ (by omega) r o h'))
  intro i t u z
  exact l i t (mem_union_left _ (mem_union_right _
    (g _ _ _ _ (r.row i t.le) (r.row _ t) u (r.step _ t) z)))

#print axioms prune
end
end SigmaAtlas

/-! The possible degrees are three, four and five. Degree three consists precisely of affine frames. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}

variable {A D : Finset Frame} {V W : Finset ℕ} {z : ℕ × ℕ}
variable {Q₀ A₀ : ℕ → ℕ}
open SigmaMoving

def Affine (f : Frame) := f.1.natDegree=1 ∧ f.2.natDegree=1

lemma Moving.sort (h : Moving f) :
    (total f=3 ∧ Affine f) ∨ ((total f=4 ∨ total f=5) ∧ Model f) := by
  obtain ⟨p,a,b⟩ := h
  unfold Affine total Model
  rcases p with ⟨e,v⟩|⟨e,v⟩
  · rw [e,natDegree_X]
    by_cases l : f.2.natDegree=1
    · exact .inl ⟨by omega,rfl,l⟩
    exact .inr ⟨by omega,.inl ⟨rfl,by omega⟩⟩
  rw [e,natDegree_X]
  by_cases l : f.1.natDegree=1
  · exact .inl ⟨by omega,l,rfl⟩
  exact .inr ⟨by omega,.inr ⟨rfl,by omega⟩⟩

lemma Moving.degree (h : Moving f) : total f=3 ∨ total f=4 ∨ total f=5 :=
  h.sort.imp And.left And.left

lemma Moving.start_degree (u : Moving f) : (start f).natDegree=total f := by
  obtain ⟨_,p,q⟩ := u
  rw [start,natDegree_mul (nz_polynomial q) (pow_ne_zero 2 (nz_polynomial p)),natDegree_pow]
  rfl

lemma Moving.finish_degree (u : Moving f) : (finish f).natDegree=total f := by
  obtain ⟨_,p,q⟩ := u
  have c : (f.1^2+f.1+1).natDegree=2*f.1.natDegree := by
    have k : f.1.natDegree< (f.1^2).natDegree := by rw [natDegree_pow];omega
    have w := natDegree_add_eq_left_of_natDegree_lt k
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one,w];omega),w,natDegree_pow]
  have d : (f.2+1).natDegree=f.2.natDegree :=
    natDegree_add_eq_left_of_natDegree_lt (by simpa only [natDegree_one] using q)
  have a : ((f.2+1)*(f.1^2+f.1+1)).natDegree=total f := by
    rw [natDegree_mul (nz_polynomial (d.symm ▸ q)) (nz_polynomial (by rw [c];omega)),c,d]
    rfl
  rw [finish,sub_eq_add_neg,natDegree_add_eq_left_of_natDegree_lt _ ,a]
  rw [a,natDegree_neg,natDegree_one,total]
  omega

#print axioms Moving.sort
#print axioms Moving.degree
#print axioms Moving.start_degree
#print axioms Moving.finish_degree
end
end SigmaAtlas

/-! The separated polynomial estimate bounds failed links in all three degrees, including the mixed pairs. A successful link must preserve degree. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}

variable {A D : Finset Frame} {V W : Finset ℕ} {z : ℕ × ℕ}
variable {Q₀ A₀ : ℕ → ℕ}
open SigmaMoving
variable {x₀ x₁ x₂ : ℕ} {F : ℕ → Frame} {Z : ℕ → ℕ} {f' : Frame}

lemma line (u : Moving f) (v : Moving g) (h : Link f g x₀ x₁) :
    total f=total g ∧ ∃ m y : ℚ,m≠0 ∧ m*x₀+y=x₁ ∧
      ∀ x : ℚ,(finish f).eval x=(start g).eval (m*x+y) := by
  obtain ⟨R,e,k⟩ := h
  have d := congrArg natDegree e
  rw [u.finish_degree,natDegree_comp,v.start_degree] at d
  have w : total f=total g ∧ R.natDegree=1 := by
    rcases u.degree with i|i|i <;> rcases v.degree with j|j|j <;>
      rw [i,j] at d ⊢ <;> omega
  refine ⟨w.1,R.coeff 1,R.coeff 0,?_,?_,?_⟩
  · rw [←w.2]
    exact leadingCoeff_ne_zero.mpr (nz_polynomial (by omega))
  · unfold Matches at k
    rw [eq_X_add_C_of_natDegree_le_one w.2.le,eval_add,eval_mul,eval_X,eval_C,eval_C] at k
    exact k
  intro x
  conv_lhs =>
    rw [e,eval_comp,eq_X_add_C_of_natDegree_le_one w.2.le,eval_add,eval_mul,eval_X,eval_C,eval_C]

lemma missed_bound (r : Scale B N) (u : Moving f) (v : Moving g) :
    (SigmaTurning.missed B f g).card≤2*B^23 := by
  have i := u.degree
  have j := v.degree
  apply card_image_le.trans
  apply r.estimate (finish f) (start g) (by rw [u.finish_degree];omega)
    (by rw [v.start_degree];omega) (by rw [v.start_degree];omega)
  · intro z e
    obtain ⟨a,b,_⟩ := in_samples.mp e
    exact ⟨a,b⟩
  intro z e R _ w l
  exact (in_samples.mp e).2.2 ⟨R,l,w⟩


def lost (B : ℕ) (A : Finset Frame) :=
  (A ×ˢ A).biUnion (fun z => missed B z.1 z.2)

lemma lost_bound (r : Scale B N) (u : ∀ f∈A,Moving f) :
    (lost B A).card≤ A.card*A.card*2*B^23 := by
  rw [mul_assoc,← card_product]
  apply card_biUnion_le_card_mul
  intro z h
  obtain ⟨p,q⟩ := mem_product.mp h
  exact missed_bound r (u _ p) (u _ q)

#print axioms line
#print axioms missed_bound
#print axioms lost_bound
end
end SigmaAtlas

/-! Parameterize affine frames through the given prime samples. A link transports a direction in the parameter to a direction on the next frame. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}

variable {A D : Finset Frame} {V W : Finset ℕ} {z : ℕ × ℕ}
variable {Q₀ A₀ : ℕ → ℕ}
open SigmaMoving
variable {x₀ x₁ x₂ : ℕ} {F : ℕ → Frame} {Z : ℕ → ℕ} {f' : Frame}

lemma affine_shift (e : P.natDegree=1) (t l s : ℚ) :
    P.eval (t+s*l)=P.eval t+s*(l*P.coeff 1) := by
  conv_lhs =>
    rw [eq_X_add_C_of_natDegree_le_one e.le,eval_add,eval_mul,eval_C,eval_X,eval_C]
  conv_rhs =>
    lhs
    rw [eq_X_add_C_of_natDegree_le_one e.le,eval_add,eval_mul,eval_C,eval_X,eval_C]
  ring

lemma shift (u : Moving f) (v : Moving g) (a : Affine f) (b : Affine g)
    (h : Link f g x₀ x₁) (e : Record f x₀ q c) (d : Record g x₁ r s)
    (l : ℚ) : ∃ m : ℚ,∀ t : ℚ,
    SigmaFlat.RowAt ((q:ℤ):ℚ) ((r:ℤ):ℚ) ((c:ℤ):ℚ) ((s:ℤ):ℚ)
      (l*f.1.coeff 1) (m*g.1.coeff 1) (l*f.2.coeff 1) (m*g.2.coeff 1) t := by
  obtain ⟨_,p,y,_,z,j⟩ := line u v h
  refine ⟨p*l,?_⟩
  intro t
  have o := j ((x₀:ℚ)+t*l)
  have w : p*((x₀:ℚ)+t*l)+y=(x₁:ℚ)+t*(p*l) := by rw [←z];ring
  simp only [finish,start,eval_sub,eval_add,eval_mul,eval_pow,eval_one,w,
    affine_shift a.1,affine_shift a.2,affine_shift b.1,affine_shift b.2,
    e.1,e.2,d.1,d.2] at o
  unfold SigmaFlat.RowAt SigmaFlat.norm
  push_cast
  exact (sub_eq_iff_eq_add.mp o).symm

#print axioms affine_shift
#print axioms shift
end
end SigmaAtlas

/-! Two adjacent transfers through three affine frames contradict the integral obstruction at the middle row. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}

variable {A D : Finset Frame} {V W : Finset ℕ} {z : ℕ × ℕ}
variable {Q₀ A₀ : ℕ → ℕ}
open SigmaMoving
variable {x₀ x₁ x₂ : ℕ} {F : ℕ → Frame} {Z : ℕ → ℕ} {f' : Frame}

theorem no_line (n : 3≤ N) (u : Moving f) (v : Moving g) (w : Moving f')
    (d : Affine f) (e : Affine g) (j : Affine f') (x : Link f g x₀ x₁)
    (y : Link g f' x₁ x₂) (h : Record f x₀ q a) (k : Record g x₁ r b)
    (t : Record f' x₂ s c) (m : Row N q a) (l : Row N r b) (o : Row N s c) : False := by
  obtain ⟨p,i⟩ := shift u v d e x h k 1
  obtain ⟨_,i'⟩ := shift v w e j y k t p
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
  rw [one_mul,← d.1] at z
  exact leadingCoeff_ne_zero.mpr (nz_polynomial u.2.1) z

#print axioms no_line
end
end SigmaAtlas

/-! Exact links turn a segment of length at least two into a nonlinear walk. The prime parameters are fresh within each frame by strict growth. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}

variable {A D : Finset Frame} {V W : Finset ℕ} {z : ℕ × ℕ}
variable {Q₀ A₀ : ℕ → ℕ}
open SigmaMoving
variable {x₀ x₁ x₂ : ℕ} {F : ℕ → Frame} {Z : ℕ → ℕ} {f' : Frame}

theorem walk (n : 3≤ N) (l : 2≤ k) (h : Run N k Q₀ A₀)
    (w : ∀ i≤ k,Moving (F i)) (u : ∀ i≤ k,Record (F i) (Z i) (Q₀ i) (A₀ i))
    (r : ∀ i< k,Link (F i) (F (i+1)) (Z i) (Z (i+1))) : Walk F Z k := by
  have t : ∀ i≤ k,total (F i)=total (F 0) := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro e
      exact (line (w i (by omega)) (w _ e) (r i e)).1.symm.trans (ih (by omega))
  have j : total (F 0)≠3 := by
    intro a
    have m (i) (e : i≤ k) : Affine (F i) := by
      have v := t i e
      rcases (w i e).sort with g|g
      · exact g.2
      have := g.1
      omega
    have x : 0≤ k := Nat.zero_le _
    have y : 1≤ k := by omega
    exact no_line n (w 0 x) (w 1 y) (w 2 l) (m 0 x) (m 1 y) (m 2 l)
      (r 0 y) (r 1 l) (u 0 x) (u 1 y) (u 2 l) (h.row 0 x) (h.row 1 y) (h.row 2 l)
  have m (i) (e : i≤ k) : Model (F i) := by
    rcases (w i e).sort with g|g
    · exact (j ((t i e).symm.trans g.1)).elim
    exact g.2
  refine ⟨m,?_,?_,?_,r⟩
  · intro i e
    rcases (u i e).orient (m i e) with ⟨a,_⟩|⟨a,_⟩
    · rw [a];exact (h.row i e).primeQ
    rw [a]
    exact (h.row i e).primeA
  · intro i e
    rw [(u i e).2]
    exact_mod_cast (show 3≤ A₀ i from n.trans (h.row i e).lowA.le)
  intro i j l t p o
  apply h.fresh l t
  rw [←(u _ l).pick_eq,←(u _ t).pick_eq,p,o]

#print axioms walk
end
end SigmaAtlas

/-! A sufficiently long segment on arbitrary nonconstant graphs hits the common list of failed transitions. The smaller prime serves as the parameter. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}

variable {A D : Finset Frame} {V W : Finset ℕ} {z : ℕ × ℕ}
variable {Q₀ A₀ : ℕ → ℕ}
open SigmaMoving
variable {x₀ x₁ x₂ : ℕ} {F : ℕ → Frame} {Z : ℕ → ℕ} {f' : Frame}

theorem stop (n : ℕ) : ∃ L : ℕ,2≤ L ∧
    ∀ N B : ℕ,3≤ N → Scale B N → ∀ A : Finset Frame,A.card≤ n → (∀ f∈A,Moving f) →
    ∀ Q₀ A₀,Run N L Q₀ A₀ → (∀ i≤ L,OnGraph A (Q₀ i) (A₀ i)) →
      ∃ i< L,(Q₀ i,A₀ i)∈lost B A := by
  obtain ⟨K,_,g⟩ := bounded n
  let L := K+2
  have e : 2≤ L := Nat.le_add_left _ _
  refine ⟨L,e,?_⟩
  intro N B n' r A u o Q₀ A₀ h v
  unfold OnGraph at v
  choose! F m p using v
  let Z (i : ℕ) := min (Q₀ i) (A₀ i)
  by_contra! b
  have w : Walk F Z L := by
    refine walk n' e h (fun i j => o _ (m i j)) p ?_
    intro i j
    by_contra a
    have z : Z (i+1) ≤ B^75 := (r.short (h.row _ j)).trans
      (Nat.pow_le_pow_right (by have := r.pos;omega) (by decide))
    exact b i j (mem_biUnion.mpr ⟨(F i,F (i+1)),mem_product.mpr
      ⟨m i j.le,m (i+1) j⟩,mem_image.mpr ⟨(Z i,Z (i+1)),in_samples.mpr
      ⟨⟨r.short (h.row _ j.le),z⟩,(p i j.le).equal (p (i+1) j) (h.step i j),a⟩,
        (p i j.le).pick_eq⟩⟩)
  exact (Nat.le_add_right K 2).not_gt (g A u F Z L w m)

#print axioms stop
end
end SigmaAtlas

/-! Combine the lists from the two sectors, the sieve, the first three minima and the failed links. All counts are uniform in the coefficients. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}

variable {A D : Finset Frame} {V W : Finset ℕ} {z : ℕ × ℕ}
variable {Q₀ A₀ : ℕ → ℕ}
open SigmaMoving
variable {x₀ x₁ x₂ : ℕ} {F : ℕ → Frame} {Z : ℕ → ℕ} {f' : Frame}

def weight (n : ℕ) := cost n+(2*n)*(2*n)*2

theorem collect (n : ℕ) : ∃ L : ℕ,0< L ∧
    ∀ N B : ℕ,3≤ N → Scale B N → Triples N B →
    ∀ T : Finset (ℕ × ℕ),Display B n T →
    ∃ S : Finset (ℕ × ℕ),S.card≤ weight n*B^23 ∧
    ∀ Q₀ A₀,Run N L Q₀ A₀ → Residues Q₀ →
    (∀ i< L,(Q₀ i,A₀ i)∈T) → ∃ i< L,(Q₀ i,A₀ i)∈S := by
  obtain ⟨K,_,f⟩ := stop (2*n)
  refine ⟨3+K+1,by omega,?_⟩
  intro N B h r v T e
  obtain ⟨D,S,a,m,c,g⟩ := prune r v e
  refine ⟨S ∪ lost B D,?_,?_⟩
  · rw [weight,add_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add c ((lost_bound r m).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul a a)))))
  intro Q₀ A₀ w x y
  by_contra! z
  have t := g _ _ _ (by omega) w x y (fun i j u => z i j (mem_union_left _ u))
  obtain ⟨i,o,d⟩ := f N B h r D a m _ _ (w.part (show 3+K≤3+K+1 by omega))
    (fun i j => t (3+i) (by omega) (by omega))
  exact z (3+i) (by omega) (mem_union_right _ d)

set_option exponentiation.threshold 600 in
lemma small_list (r : Scale B N) (u : (weight n)^25≤ B)
    (a : T.card≤ weight n*B^23) : T.card^25≤ N^24 := by
  apply (Nat.pow_le_pow_left a _).trans
  rw [mul_pow,←pow_mul]
  apply (Nat.mul_le_mul_right _ u).trans
  rw [←pow_succ' B 575,show 575+1=24*24 by rfl,pow_mul]
  exact Nat.pow_le_pow_left r.lower _

#print axioms collect
#print axioms small_list
end
end SigmaAtlas

/-! Uniform hitting on a moving plane curve. The exceptional set records exact prime pairs on the curve, at nonterminal rows. It is independent of the segment and the ambient chain. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}

variable {A D : Finset Frame} {V W : Finset ℕ} {z : ℕ × ℕ}
variable {Q₀ A₀ : ℕ → ℕ}
open SigmaMoving
variable {x₀ x₁ x₂ : ℕ} {F : ℕ → Frame} {Z : ℕ → ℕ} {f' : Frame}

theorem hit (n : ℕ) : ∃ L : ℕ,0< L ∧ ∀ᶠ N : ℕ in atTop,
    ∀ T : Finset (ℕ × ℕ),OnCurve n T →
    ∃ S : Finset (ℕ × ℕ), S⊆T ∧ S.card^25≤ N^24 ∧
    ∀ Q₀ A₀,Run N L Q₀ A₀ → Residues Q₀ →
      (∀ i< L,(Q₀ i,A₀ i)∈T) → ∃ i< L,(Q₀ i,A₀ i)∈S := by
  obtain ⟨L,p,e⟩ := collect n
  obtain ⟨K,u⟩ := eventually_atTop.mp (display n)
  refine ⟨L,p,?_⟩
  filter_upwards [scales (max K ((weight n)^25)),triples,eventually_ge_atTop 3]
    with N b v y
  obtain ⟨B,o,r⟩ := b
  obtain ⟨k,t⟩ := max_le_iff.mp o
  intro T h
  let U := T.filter (fun z => Row N z.1 z.2)
  have w := u B k N r U (fun _ j => (mem_filter.mp j).2)
    (restrict_curve h (filter_subset _ _))
  obtain ⟨S,c,j⟩ := e N B y r (v B r) U w
  refine ⟨S ∩ T,inter_subset_right,small_list r t (le_trans (card_le_card inter_subset_left) c),?_⟩
  intro Q₀ A₀ g d z
  obtain ⟨i,a,f⟩ := j Q₀ A₀ g d (fun i m => mem_filter.mpr ⟨z i m,g.row _ m.le⟩)
  exact ⟨i,a,mem_inter.mpr ⟨f,z i a⟩⟩

#print axioms hit
end
end SigmaAtlas

/-! Pass to ordinary plane polynomials with integer coefficients, evaluated first at the square base and then at the cofactor. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}

variable {A D : Finset Frame} {V W : Finset ℕ} {z : ℕ × ℕ}
variable {Q₀ A₀ : ℕ → ℕ}
open SigmaMoving
variable {x₀ x₁ x₂ : ℕ} {F : ℕ → Frame} {Z : ℕ → ℕ} {f' : Frame}

variable {Y : Polynomial (ℤ[X])}

def Bidegree (n : ℕ) (Y : Polynomial (ℤ[X])) : Prop :=
  Y≠0 ∧ Y.natDegree< n ∧ ∀ j : ℕ,(Y.coeff j).natDegree< n

def coeffs (n : ℕ) (Y : Polynomial (ℤ[X])) (i : Fin n × Fin n) : ℤ :=
  (Y.coeff i.2.val).coeff i.1.val

lemma series_eq {R : Type} [CommRing R] (p : R[X]) (d : p.natDegree< n) :
    series (fun i : Fin n => p.coeff i.val)=p := by
  unfold series
  rw [Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i)*X^i) n]
  exact (p.as_sum_range_C_mul_X_pow' d).symm

lemma Bidegree.expand (h : Bidegree n Y) :
    series (col (coeffs n Y))=Y := by
  have w : col (coeffs n Y) = fun i : Fin n => Y.coeff i.val :=
    funext fun i => series_eq (n:=n) (Y.coeff i.val) (h.2.2 i.val)
  rw [w]
  exact series_eq _ h.2.1

lemma Bidegree.nonzero (h : Bidegree n Y) : coeffs n Y≠0 := by
  intro e
  apply h.1
  have b := h.expand
  rw [e] at b
  simpa [series,col] using b.symm

lemma Bidegree.curve (h : Bidegree n Y) (g : ∀ z∈T,Y.evalEval (z.1:ℤ) (z.2:ℤ)=0) :
    OnCurve n T := by
  refine ⟨coeffs n Y,h.nonzero,?_⟩
  intro z hz
  have w := g z hz
  rw [←h.expand,evalEval,series_at,eval_finsetSum] at w
  rw [SigmaLinear.value,specialization,series_at]
  simpa only [eval_mul,eval_pow,eval_C,params] using w

#print axioms series_eq
#print axioms Bidegree.expand
#print axioms Bidegree.nonzero
#print axioms Bidegree.curve
end
end SigmaAtlas

/-! The same list works for every subsegment of every chain, with no cap on the height of the equation and no condition on the last row beyond the prime box. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}

variable {A D : Finset Frame} {V W : Finset ℕ} {z : ℕ × ℕ}
variable {Q₀ A₀ : ℕ → ℕ}
open SigmaMoving
variable {x₀ x₁ x₂ : ℕ} {F : ℕ → Frame} {Z : ℕ → ℕ} {f' : Frame}
variable {Y : Polynomial (ℤ[X])} {L : ℕ}

def ZeroAt (Y : Polynomial (ℤ[X])) (q a : ℕ) := Y.evalEval (q:ℤ) (a:ℤ)=0

def Inside (Y : Polynomial (ℤ[X])) (Q₀ A₀ : ℕ → ℕ) (j L : ℕ) :=
  ∀ i< L,ZeroAt Y (Q₀ (j+i)) (A₀ (j+i))

def AllSegments (N L : ℕ) (Y : Polynomial (ℤ[X])) (S : Finset (ℕ × ℕ)) :=
  ∀ k Q₀ A₀,Run N k Q₀ A₀ → ∀ j,j+L≤ k → Q₀ (j+1)%3=2 → Q₀ (j+2)%3=2 →
    Inside Y Q₀ A₀ j L → ∃ i,j≤ i ∧ i< j+L ∧ (Q₀ i,A₀ i)∈S

def box (N : ℕ) (Y : Polynomial (ℤ[X])) :=
  (range (N^2+1) ×ˢ range (N^3+1)).filter (fun z => Row N z.1 z.2 ∧ ZeroAt Y z.1 z.2)

lemma in_box (t : Row N q a) (m : ZeroAt Y q a) : (q,a)∈box N Y := by
  have h : SigmaThreeMin.Row N q a := ⟨t.primeQ,t.primeA,t.lowQ,t.lowA,t.size⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h.base),
    mem_range.mpr (Nat.lt_succ_of_le h.other)⟩,t,m⟩

theorem uniform (n : ℕ) : ∃ L : ℕ,0< L ∧ ∀ᶠ N : ℕ in atTop,
    ∀ Y : Polynomial (ℤ[X]),Bidegree n Y →
    ∃ S : Finset (ℕ × ℕ), S⊆box N Y ∧ S.card^25≤ N^24 ∧ AllSegments N L Y S := by
  obtain ⟨L,p,o⟩ := hit n
  refine ⟨L,p,?_⟩
  filter_upwards [o] with N w
  intro Y d
  obtain ⟨S,e,c,t⟩ := w (box N Y) (d.curve (fun _ u => (mem_filter.mp u).2.2))
  refine ⟨S,e,c,?_⟩
  intro k Q₀ A₀ h j l a b g
  obtain ⟨i,m,r⟩ := t _ _ (h.part l) ⟨a,b⟩
    (fun i u => in_box (h.row (j+i) (by omega)) (g i u))
  exact ⟨j+i,by omega,by omega,r⟩

#print axioms in_box
#print axioms uniform
end
end SigmaAtlas

/-! On an actual transition its input pair determines the output pair uniquely. This gives a list of signed differences of no greater cardinality. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}

variable {A D : Finset Frame} {V W : Finset ℕ} {z : ℕ × ℕ}
variable {Q₀ A₀ : ℕ → ℕ}
open SigmaMoving
variable {x₀ x₁ x₂ : ℕ} {F : ℕ → Frame} {Z : ℕ → ℕ} {f' : Frame}
variable {Y : Polynomial (ℤ[X])} {L : ℕ}

lemma unique_pair {q a x b : ℕ} (p : q.Prime) (r : a.Prime) (g : x.Prime)
    (w : b*x^2=a*q^2) : x=q ∧ b=a := by
  have v : x^2 ∣ a*q^2 := w ▸ dvd_mul_left _ _
  have e : x ∣ q := by
    have d := g.dvd_mul.mp (dvd_trans (dvd_pow_self x (by decide : 2≠0)) v)
    rcases d with k|k
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq g r).mp k
      rw [pow_two x] at v
      exact g.dvd_of_dvd_pow (Nat.dvd_of_mul_dvd_mul_left g.pos v)
    exact g.dvd_of_dvd_pow k
  obtain rfl := (Nat.prime_dvd_prime_iff_eq g p).mp e
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (pow_pos g.pos 2) w⟩

lemma exceptional (B : Finset (ℕ × ℕ)) :
    ∃ E : Finset (ℤ × ℤ), E.card ≤ B.card ∧
      ∀ q a v b : ℕ, (q,a) ∈ B → v.Prime → b.Prime → b*v^2+1=(a+1)*(q^2+q+1) →
        ((v:ℤ)-q,(b:ℤ)-a) ∈ E := by
  let nextPair (z y : ℕ × ℕ) := y.1.Prime ∧ y.2*y.1^2+1=(z.2+1)*(z.1^2+z.1+1)
  let f (z : ℕ × ℕ) : ℤ × ℤ :=
    if h : ∃ y, nextPair z y then ((h.choose.1:ℤ)-z.1,(h.choose.2:ℤ)-z.2) else (0,0)
  refine ⟨B.image f,card_image_le,?_⟩
  intro q a v b u p r t
  refine mem_image.mpr ⟨(q,a),u,?_⟩
  unfold f
  split
  · rename_i h
    obtain ⟨l,m⟩ := unique_pair p r h.choose_spec.1
      (Nat.add_right_cancel (h.choose_spec.2.trans t.symm))
    rw [l,m]
  · rename_i h
    exact (h ⟨(v,b),p,t⟩).elim


def Signed (N L : ℕ) (Y : Polynomial (ℤ[X])) (E : Finset (ℤ × ℤ)) :=
  ∀ k Q₀ A₀,Run N k Q₀ A₀ → ∀ j,j+L≤ k → Q₀ (j+1)%3=2 → Q₀ (j+2)%3=2 →
    Inside Y Q₀ A₀ j L →
    ∃ i,j≤ i ∧ i< j+L ∧ ((Q₀ (i+1):ℤ)-Q₀ i,(A₀ (i+1):ℤ)-A₀ i)∈E

theorem signed (n : ℕ) : ∃ L M : ℕ,0< L ∧ ∀ N≥ M,
    ∀ Y : Polynomial (ℤ[X]),Bidegree n Y →
    ∃ E : Finset (ℤ × ℤ), E.card^25≤ N^24 ∧ Signed N L Y E := by
  obtain ⟨L,p,o⟩ := uniform n
  obtain ⟨M,m⟩ := eventually_atTop.mp o
  refine ⟨L,M,p,?_⟩
  intro N t Y e
  obtain ⟨S,_,c,w⟩ := m N t Y e
  obtain ⟨E,b,h⟩ := exceptional S
  refine ⟨E,(Nat.pow_le_pow_left b _).trans c,?_⟩
  intro k Q₀ A₀ u j l a v g
  obtain ⟨i,x,y,r⟩ := w _ _ _ u j l a v g
  have z := u.row (i+1) (by omega)
  exact ⟨i,x,y,h _ _ _ _ r z.primeQ z.primeA (u.step i (by omega))⟩

#print axioms unique_pair
#print axioms exceptional
#print axioms signed
end
end SigmaAtlas

/-! A family of up to N to the power 1/50 moving equations can be selected at each scale. The segment may choose its own member of this common family. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}

variable {A D : Finset Frame} {V W : Finset ℕ} {z : ℕ × ℕ}
variable {Q₀ A₀ : ℕ → ℕ}
open SigmaMoving
variable {x₀ x₁ x₂ : ℕ} {F : ℕ → Frame} {Z : ℕ → ℕ} {f' : Frame}
variable {Y : Polynomial (ℤ[X])} {L : ℕ}

def Joint (N L : ℕ) (U : Finset (Polynomial (ℤ[X]))) (E : Finset (ℤ × ℤ)) :=
  ∀ Y∈U,Signed N L Y E

theorem many (n : ℕ) : ∃ L M : ℕ,0< L ∧ ∀ N≥ M,
    ∀ U : Finset (Polynomial (ℤ[X])),U.card^50≤ N → (∀ Y∈U,Bidegree n Y) →
    ∃ E : Finset (ℤ × ℤ), E.card^50≤ N^49 ∧ Joint N L U E := by
  obtain ⟨L,M,p,w⟩ := signed n
  refine ⟨L,M,p,?_⟩
  intro N t U b d
  choose! S h g using fun Y u => w N t Y (d Y u)
  refine ⟨U.biUnion S,?_,?_⟩
  · rcases U.eq_empty_or_nonempty with e|e
    · simp [e]
    obtain ⟨Y,a,m⟩ := exists_max_image U (fun y => (S y).card) e
    have v : (U.biUnion S).card≤ U.card*(S Y).card := by
      apply card_biUnion_le_card_mul
      exact m
    apply (Nat.pow_le_pow_left v 50).trans
    rw [mul_pow]
    have k : (S Y).card^50≤ N^48 := by
      rw [show 50=25*2 by rfl,show 48=24*2 by rfl,pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (h Y a) 2
    exact (Nat.mul_le_mul b k).trans_eq (pow_succ' N 48).symm
  intro Y u k Q₀ A₀ r j l a v e
  obtain ⟨i,x,y,m⟩ := g Y u k Q₀ A₀ r j l a v e
  exact ⟨i,x,y,mem_biUnion.mpr ⟨Y,u,m⟩⟩

#print axioms many
end
end SigmaAtlas

/-! Connection to the signed difference target H2 of reduction R2.H2.R3. Concentration is a hypothesis, with a common family at each scale and a uniform bound on bidegrees. -/

namespace SigmaAtlas
noncomputable section
open Filter Finset Polynomial
open SigmaTurning
open scoped Classical

variable {P Q R : ℚ[X]} {H G : ℤ[X]}
variable {p n d k N B i j t q a r b s c : ℕ}
variable {T U : Finset (ℕ × ℕ)} {f g : Frame}

variable {A D : Finset Frame} {V W : Finset ℕ} {z : ℕ × ℕ}
variable {Q₀ A₀ : ℕ → ℕ}
open SigmaMoving
variable {x₀ x₁ x₂ : ℕ} {F : ℕ → Frame} {Z : ℕ → ℕ} {f' : Frame}
variable {Y : Polynomial (ℤ[X])} {L : ℕ}

def H2 : Prop :=
  ∃ L d N₀ : ℕ, 0 < L ∧ 0 < d ∧ ∀ N ≥ N₀, ∃ S : Finset (ℤ × ℤ),
    S.card^(d+1) ≤ N^d ∧
    ∀ a r : ℕ → ℕ,
      (∀ i ≤ L, (a i).Prime ∧ (r i).Prime ∧ a i ≠ r i ∧
        a i % 12 = 1 ∧ r i % 3 = 2 ∧ N < a i ∧ N < r i ∧ a i * r i^2 ≤ N^5) →
      (∀ i < L, a (i+1) * r (i+1)^2 + 1 = (a i+1) * (r i^2+r i+1)) →
      ∃ i < L, ((r (i+1):ℤ)-r i, (a (i+1):ℤ)-a i) ∈ S

def Concentration : Prop :=
  ∃ n : ℕ, ∀ L : ℕ, 2≤ L → ∃ K M : ℕ,0< K ∧
    ∀ N≥ M,∃ U : Finset (Polynomial (ℤ[X])),U.card^50≤ N ∧ (∀ Y∈U,Bidegree n Y) ∧
    ∀ a r : ℕ → ℕ,
      (∀ i ≤ K, (a i).Prime ∧ (r i).Prime ∧ a i ≠ r i ∧
        a i % 12 = 1 ∧ r i % 3 = 2 ∧ N < a i ∧ N < r i ∧ a i * r i^2 ≤ N^5) →
      (∀ i < K, a (i+1) * r (i+1)^2 + 1 = (a i+1) * (r i^2+r i+1)) →
      ∃ Y∈U,∃ j,j+L≤ K ∧ Inside Y r a j L

theorem of_concentration (h : Concentration) : H2 := by
  obtain ⟨n,t⟩ := h
  obtain ⟨L,M,p,o⟩ := many n
  obtain ⟨K,T,v,e⟩ := t (L+2) (by omega)
  refine ⟨K,49,max M T,v,by decide,?_⟩
  intro N r
  obtain ⟨U,b,d,w⟩ := e N (by omega)
  obtain ⟨S,y,g⟩ := o N (by omega) U b d
  refine ⟨S,y,?_⟩
  intro A₀ Q₀ c u
  obtain ⟨Y,m,j,l,a⟩ := w A₀ Q₀ c u
  have z : Run N K Q₀ A₀ := by
    refine ⟨?_,u⟩
    intro i q
    obtain ⟨f,k,_,_,_,x,y,r⟩ := c i q
    exact ⟨k,f,y,x,r⟩
  have s (i) (q : i≤ K) := (c i q).2.2.2.2.1
  obtain ⟨i,_,k,x⟩ := g Y m _ _ _ z j (by omega) (s _ (by omega)) (s _ (by omega))
    (fun i q => a i (by omega))
  exact ⟨i,by omega,x⟩

#print axioms of_concentration
end
end SigmaAtlas
