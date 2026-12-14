import SigmaCollisionAll
import SigmaSeparatedAll

/-! When the later base divides the earlier cyclotomic value, one of four residues determines both middle coordinates. -/

namespace SigmaSkipping
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaThreeMin (Step phi qa env)
open SigmaTurning (Run Scale)
open SigmaCollision (quartic cycl eliminate)

variable {N q r z s a b c k B p t h i j d w : ℕ}
variable {Q A : ℕ → ℕ} {V S : Finset ℕ} {J : Finset (ℕ × ℕ)}

def other {z : ℕ} (x : ZMod z) := -((x^2)⁻¹)

lemma residues (h : Step N q a r b) (g : Step N r b z c)
    (d : z∣phi q) : quartic (r:ZMod z)=0 ∧ (b:ZMod z)=other (r:ZMod z) := by
  let : Fact z.Prime := ⟨g.dst.qp⟩
  have y := eliminate h g d (dvd_pow_self _ (by decide : 2≠0))
  have v := (ZMod.intCast_zmod_eq_zero_iff_dvd _ z).mpr y
  have l : (b:ZMod z)*(r:ZMod z)^2+1=0 := by
    have m := congrArg (fun i : ℕ => (i:ZMod z)) h.eq
    simpa [(ZMod.natCast_eq_zero_iff _ z).mpr d] using m
  have w : -(b:ZMod z)=((r:ZMod z)^2)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by linear_combination -l)
  refine ⟨?_,by unfold other;rw [←w,neg_neg]⟩
  simpa [quartic,cycl] using v

lemma roots (z : ℕ) [Fact z.Prime] :
    ∃ U : Finset (ZMod z),U.card≤4 ∧ ∀ u : ZMod z,quartic u=0 → u∈U := by
  let F := quartic (X : (ZMod z)[X])
  have n : F≠0 := by
    intro h
    have v := congrArg (eval (0:ZMod z)) h
    simp [F,quartic,cycl] at v
  have d : F.natDegree≤4 := by
    unfold F quartic cycl
    compute_degree!
  refine ⟨F.roots.toFinset,(Multiset.toFinset_card_le _).trans ((card_roots' _).trans d),?_⟩
  intro u v
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots n).mpr
  simpa [IsRoot,F,quartic,cycl] using v

#print axioms residues
#print axioms roots
end
end SigmaSkipping

/-! Lift the two possible observations modulo the third base only for the smaller middle coordinate. -/

namespace SigmaSkipping
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaThreeMin (Step phi qa env)
open SigmaTurning (Run Scale)
open SigmaCollision (quartic cycl eliminate)

variable {N q r z s a b c k B p t h i j d w : ℕ}
variable {Q A : ℕ → ℕ} {V S : Finset ℕ} {J : Finset (ℕ × ℕ)}

lemma minima (g : Scale B N) (p : z.Prime) (l : N< z) :
    ∃ S : Finset ℕ,S.card≤8*(B^18+1) ∧
      ∀ q a r b c,Step N q a r b → Step N r b z c → z∣phi q → min r b∈S := by
  let : Fact z.Prime := ⟨p⟩
  obtain ⟨U,h,t⟩ := roots z
  let V := U ∪ U.image other
  have k : V.card≤8 := (card_union_le _ _).trans ((Nat.add_le_add h
    (card_image_le.trans h)).trans (by decide))
  have w (u : ZMod z) : ∃ F : Finset ℕ,F.card≤ B^18+1 ∧
      ∀ j : ℕ,j≤ B^42 → (j:ZMod z)=u → j∈F := by
    obtain ⟨F,c,e⟩ := SigmaAtlas.root_list (X_sub_C_ne_zero u) (g.lower.trans l.le)
    rw [natDegree_X_sub_C,one_mul] at c
    exact ⟨F,c,fun j b v => e j b (by simp [v])⟩
  choose F f m using w
  refine ⟨V.biUnion F,(card_biUnion_le_card_mul _ _ _ (fun u _ => f u)).trans
    (Nat.mul_le_mul_right _ k),?_⟩
  intro q a r b c x y d
  obtain ⟨i,j⟩ := residues x y d
  have bnd := g.short (show SigmaTurning.Row N r b from
    ⟨x.dst.qp,x.dst.ap,x.dst.lq,x.dst.la,x.dst.cap⟩)
  have v := t _ i
  have u : (↑(min r b):ZMod z)∈V := by
    rcases le_total r b with e|e
    · rw [min_eq_left e]
      exact mem_union_left _ v
    rw [min_eq_right e,j]
    exact mem_union_right _ (mem_image_of_mem other v)
  exact mem_biUnion.mpr ⟨_,u,m _ _ bnd rfl⟩

#print axioms minima
end
end SigmaSkipping

/-! For a common factor, three transitions suffice. A fixed middle minimum is handled in either orientation. -/

namespace SigmaSkipping
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaThreeMin (Step phi qa env)
open SigmaTurning (Run Scale)
open SigmaCollision (quartic cycl eliminate)

variable {N q r z s a b c k B p t h i j d w : ℕ}
variable {Q A : ℕ → ℕ} {V S : Finset ℕ} {J : Finset (ℕ × ℕ)}

def Mixed (N q z : ℕ) (J : Finset (ℕ × ℕ)) :=
  ∀ a r b c s w,Step N q a r b → Step N r b z c → Step N z c s w →
    z∣phi q → (q,a)∈J

lemma size (n : 32≤ B) (x : S.card≤8*(B^18+1)) (d : J.card≤ S.card*(B+B)) :
    J.card≤ B^20 := by
  have l : 1≤ B^18 := pow_pos (by omega : 0< B) 18
  calc
    J.card ≤ 8*(B^18+1)*(B+B) := d.trans (Nat.mul_le_mul_right _ x)
    _ ≤ 8*(B^18+B^18)*(B+B) := by gcongr
    _ = 32*B^19 := by ring
    _ ≤ B*B^19 := Nat.mul_le_mul_right _ n
    _ = B^20 := by ring

def Two (N : ℕ) :=
   ∀ q r,∃ J : Finset (ℕ × ℕ),J.card^25≤ N ∧
      ∀ a b z c s w,Step N q a r b → Step N r b z c → Step N z c s w → (q,a)∈J

lemma middle (n : 32≤ B) (g : Scale B N) (e : Two N)
    (v : env N^2≤ B) (q z : ℕ) :
    ∃ J : Finset (ℕ × ℕ),J.card≤ B^20 ∧ Mixed N q z J := by
  by_cases k : z.Prime ∧ N< z
  · obtain ⟨S,x,t⟩ := minima g k.1 k.2
    choose F f y using e q
    choose G l m using qa N q
    refine ⟨S.biUnion (fun i => F i∪G i),size n x ?_,?_⟩
    · apply card_biUnion_le_card_mul
      intro i _
      have u : (F i).card≤ B := (Nat.pow_le_pow_iff_left (by decide : 25≠0)).mp
        ((f i).trans g.upper)
      exact (card_union_le _ _).trans (Nat.add_le_add u ((l i).trans v))
    intro a r b c s w u h j d
    have p := t _ _ _ _ _ u h d
    rcases le_total r b with aa|aa
    · rw [min_eq_left aa] at p
      exact mem_biUnion.mpr ⟨_,p,mem_union_left _ (y _ _ _ _ _ _ _ u h j)⟩
    rw [min_eq_right aa] at p
    exact mem_biUnion.mpr ⟨_,p,mem_union_right _ (m _ _ _ u)⟩
  exact ⟨∅,by simp,fun _ _ _ _ _ _ _ h _ _ => (k ⟨h.dst.qp,h.dst.lq⟩).elim⟩

#print axioms size
#print axioms middle
end
end SigmaSkipping

/-! Only the first base needs to be prescribed for the branch with a common prime. Take the union over all later bases that divide its cyclotomic factor. -/

namespace SigmaSkipping
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaThreeMin (Step phi qa env)
open SigmaTurning (Run Scale)
open SigmaCollision (quartic cycl eliminate)

variable {N q r z s a b c k B p t h i j d w : ℕ}
variable {Q A : ℕ → ℕ} {V S : Finset ℕ} {J : Finset (ℕ × ℕ)}

def Overlap (N q : ℕ) (J : Finset (ℕ × ℕ)) := ∀ z,Mixed N q z J

theorem common :
    ∀ᶠ N : ℕ in atTop,∀ q : ℕ,∃ J : Finset (ℕ × ℕ),J.card^8≤ N^7 ∧ Overlap N q J := by
  obtain ⟨L,h⟩ := SigmaThreeMin.slow 25 (by decide)
  filter_upwards [SigmaTurning.scales 32,SigmaCollision.adjacent 25 (by decide),
    eventually_ge_atTop L] with N l c t
  obtain ⟨B,n,g⟩ := l
  have v : env N^2≤ B := by
    apply (Nat.pow_le_pow_iff_left (by decide : 25≠0)).mp
    exact (Nat.pow_le_pow_left (by omega : env N^2≤13*env N^2) _).trans ((h _ t).trans g.upper)
  intro q
  by_cases u : phi q≤ N^5
  · have m : (phi q).divisors.card≤ B :=
      (Nat.le_self_pow (by decide : 2≠0) _).trans ((SigmaThreeMin.small u).trans v)
    choose F f a using middle n g c v q
    refine ⟨(phi q).divisors.biUnion F,?_,?_⟩
    · have x := (card_biUnion_le_card_mul (phi q).divisors F _ (fun i _ => f i)).trans
        (Nat.mul_le_mul_right _ m)
      apply (Nat.pow_le_pow_left x 8).trans
      rw [←pow_succ',←pow_mul,show 21*8=24*7 by decide,pow_mul]
      exact Nat.pow_le_pow_left g.lower _
    intro z a₀ r b c₀ s w w₀ w₁ w₂ p
    have mem := Nat.mem_divisors.mpr ⟨p, (Nat.succ_ne_zero _ : phi q≠0)⟩
    exact mem_biUnion.mpr ⟨z,mem,a z _ _ _ _ _ _ w₀ w₁ w₂ p⟩
  exact ⟨∅,by simp,fun _ _ _ _ _ _ _ w _ _ _ => (u w.src.phi).elim⟩

theorem bound :
    ∀ᶠ N : ℕ in atTop,∀ q z : ℕ,∃ S : Finset (ℕ × ℕ),
      S.card^96≤ N^95 ∧ SigmaSeparated.Starts N q z S := by
  filter_upwards [common,SigmaSeparated.bound,eventually_ge_atTop 1] with N c f n
  intro q z
  by_cases h : z.Coprime (phi q)
  · exact f q z h
  obtain ⟨J,d,m⟩ := c q
  refine ⟨J,?_,?_⟩
  · rw [show J.card^96=(J.card^8)^12 by rw [←pow_mul]]
    apply (Nat.pow_le_pow_left d 12).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right n (by decide)
  rintro Q A u rfl rfl
  have g := SigmaReturns.step u (by decide : 1<4)
  have l := (not_not.mp (mt g.dst.qp.coprime_iff_not_dvd.mpr h))
  exact m _ _ _ _ _ _ _ (SigmaReturns.step u (by decide : 0<4)) g
    (SigmaReturns.step u (by decide : 2<4)) l

#print axioms common
#print axioms bound
end
end SigmaSkipping

/-! A common signed list for an arbitrary list of pairs at distance two. No congruences are required. -/

namespace SigmaSkipping
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaThreeMin (Step phi qa env)
open SigmaTurning (Run Scale)
open SigmaCollision (quartic cycl eliminate)

variable {N q r z s a b c k B p t h i j d w : ℕ}
variable {Q A : ℕ → ℕ} {V S : Finset ℕ} {J : Finset (ℕ × ℕ)}

theorem many :
    ∀ᶠ N : ℕ in atTop, ∀ B : Finset (ℕ × ℕ), B.card^192≤ N →
      ∃ S : Finset (ℕ × ℕ), S.card^192≤ N^191 ∧
      ∀ q z, (q,z)∈B → SigmaSeparated.Starts N q z S := by
  filter_upwards [bound] with N g
  intro B u
  choose D d f using fun p : ℕ × ℕ => g p.1 p.2
  refine ⟨B.biUnion D,?_,?_⟩
  · rcases B.eq_empty_or_nonempty with rfl|v
    · simp
    obtain ⟨p,_,m⟩ := exists_max_image B (fun p => (D p).card) v
    apply (Nat.pow_le_pow_left (card_biUnion_le_card_mul _ _ _ m) _).trans
    rw [mul_pow,show (D p).card^192=((D p).card^96)^2 by rw [←pow_mul]]
    apply (Nat.mul_le_mul u (Nat.pow_le_pow_left (d p) 2)).trans
    rw [←pow_mul,←pow_succ']
  intro q z p Q A r x y
  exact mem_biUnion.mpr ⟨_,p,f _ _ _ r x y⟩

theorem signed :
    ∀ᶠ N : ℕ in atTop, ∀ B : Finset (ℕ × ℕ), B.card^192≤ N →
      ∃ E : Finset (ℤ × ℤ), E.card^192≤ N^191 ∧
      ∀ H Q A,Run N H Q A → ∀ i,i+4≤ H → (Q i,Q (i+2))∈B →
        ((Q (i+1):ℤ)-Q i,(A (i+1):ℤ)-A i)∈E := by
  filter_upwards [many] with N h
  intro B b
  obtain ⟨S,d,f⟩ := h B b
  obtain ⟨E,e,w⟩ := SigmaAtlas.exceptional S
  refine ⟨E,(Nat.pow_le_pow_left e _).trans d,?_⟩
  intro H Q A r i u p
  have g := f _ _ p _ _ (r.part u) rfl rfl
  have x := r.row (i+1) (by omega)
  exact w _ _ _ _ g x.primeQ x.primeA (r.step i (by omega))

#print axioms many
#print axioms signed
end
end SigmaSkipping
