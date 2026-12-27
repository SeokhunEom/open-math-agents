import SigmaMooringAll

/-! A prescribed number of free steps still permits a linear parameter
bound. The exponent bounding the initial values can be chosen arbitrarily. -/

namespace SigmaMooring
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical
open SigmaSequence (Fuel)
open SigmaLookup (rate_top)
open SigmaZinnia (finite copies dimension)
open SigmaTri (cl Choice index first)
open SigmaQuint (Offset)
open SigmaBay (origin)
open SigmaCopies (pull pull_at)
open SigmaSounding (Bundle Covers)
open SigmaMarsh (Sample)
open IntermediateField
variable {u v : Ultrafilter ℕ} {V H K p x : ℕ → ℕ} {l : Tendsto V u atTop}
variable {ε : ℝ} {w : ℕ}

theorem linear (l : Tendsto V u atTop) (p : 0<ε) (depth w : ℕ) :
    ∃ k : ℕ,∀ S : Set (U u),S.Finite → (∀ a∈S,a∈small (rate_top l)) →
      ∃ m : ℕ,∀ h : Fin m → ℕ → ℕ,(∀ j,∀ᶠ i in u,0< h j i ∧ h j i≤ V i^w) →
      ∃ T : Finset (U u),T.card < m*k ∧ Safe l ε depth (adjoin ℚ (T : Set (U u))) ∧
        S⊆(cl (T : Set (U u)) : Set (U u)) ∧ ∀ j,N u (h j)∈cl (T : Set (U u)) := by
  obtain ⟨d,t⟩ := exists_nat_gt (((w:ℝ)+1)/ε)
  have e := (div_lt_iff₀ p).mp t
  refine ⟨d*depth+2,?_⟩
  intro S fin bound
  obtain ⟨β,_,g⟩ := finite l fin bound
  obtain ⟨r,y⟩ := exists_nat_gt β
  let m := fin.toFinset.card+r+1
  have h₁ : fin.toFinset.card< m := by unfold m;omega
  have h₂ : 0<(m:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h₁
  have h₃ : β<(m:ℝ) := y.trans_le (by exact_mod_cast (by unfold m;omega : r≤ m))
  refine ⟨m,?_⟩
  intro f a
  let R := univ.image (N u ∘ f)
  have v := copies g f a univ
  rw [card_univ,Fintype.card_fin,←coe_image] at v
  have z : β+(m:ℝ)*w < ((m*d:ℕ):ℝ)*ε := by
    rw [Nat.cast_mul,mul_assoc]
    linarith only [h₃,mul_lt_mul_of_pos_left e h₂]
  obtain ⟨T,k,_,q⟩ := stop v depth (m*d) z
  refine ⟨fin.toFinset ∪ R ∪ T,?_,?_⟩
  · apply (card_union_le _ _).trans_lt
    apply (Nat.add_le_add (card_union_le _ _) k).trans_lt
    have r₀ : R.card≤ m := card_image_le.trans (by simp)
    rw [Nat.mul_add,←Nat.mul_assoc]
    omega
  rw [coe_union,coe_union,fin.coe_toFinset]
  refine ⟨q,fun _ h => le_acl _ (subset_adjoin _ _ (.inl (.inl h))),?_⟩
  intro i
  exact le_acl _ (subset_adjoin _ _ (.inl (.inr (mem_image_of_mem _ (mem_univ i)))))

variable {f : ℕ → Offset u V} {y : ℕ → ℕ → ℕ}
variable {D : ℕ → Set (U u)} {t : ℕ → SigmaTri.Sample}

theorem scarce_of (b : Bundle l x p f y D v t)
    (cap : ∀ᶠ i in u,0< origin x p i ∧ origin x p i≤ V i^w) (a : 0<ε) (depth : ℕ) :
    ∃ E : IntermediateField ℚ (U v),Safe (l.comp b.samples.head) ε depth E ∧ ¬Covers b E.acl := by
  obtain ⟨k,g⟩ := linear (l.comp b.samples.head) a depth w
  obtain ⟨m,h⟩ := g _ ((b.inputs.finite k).image (pull b.samples.head)) (b.labels k)
  obtain ⟨q,e⟩ := b.samples.free k m
  have r (q : Choice t) : ∀ᶠ i in v,0< (origin x p ∘ index t q) i ∧
      (origin x p ∘ index t q) i≤ (V ∘ first t) i^w := by
    filter_upwards [(b.samples.projects q).eventually cap] with i p
    simpa only [Function.comp_apply,b.samples.scale q] using p
  obtain ⟨T,t,c,d,a⟩ := h (fun j => origin x p ∘ index _ (q j)) (fun j => r (q j))
  refine ⟨_,c,?_⟩
  intro z
  have j := dimension (F:=T) e (fun w =>
    b.inside (q w.1) z (k:=k) (fun z l => d ⟨z,l,rfl⟩)
      (by rw [show pull (b.samples.projects (q w.1)) (N u (origin x p))=_
        from pull_at (b.samples.projects (q w.1)) (origin x p)];exact a w.1)
      w.2.val w.2.isLt)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at j
  exact t.not_ge j

theorem scarce (s : Sample u x V H K p) (b : Bundle s.top x p f y D v t)
    (a : 0<ε) (depth : ℕ) :
    ∃ E : IntermediateField ℚ (U v),
      Safe (s.top.comp b.samples.head) ε depth E ∧ ¬Covers b E.acl :=
  scarce_of b (SigmaSounding.start s) a depth

#print axioms linear
#print axioms scarce_of
#print axioms scarce

end
end SigmaMooring
