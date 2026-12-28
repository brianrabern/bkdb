import PairClosure

/-! Two prescribed exterior colorings may be kept together using one
linear equation per low component. Four contacts suffice and can be necessary. -/
namespace Reopen.Door.Clear.Tri.Signed.Binary
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U : Finset V} {w : V → ℤ} {g : V → ℕ} {τ : ℕ → ℕ}

omit [Fintype V] [DecidableEq V] in
theorem twice (p : Involutive τ) (g : V → ℕ) (a b : V → Bool) :
    shift τ (shift τ g a) (fun v => xor (a v) (b v)) = shift τ g b := by
  funext x
  cases e : a x <;> cases h : b x <;> simp [shift,e,h,p (g x)]

def check4 (x y u v : V) (s : V → Bool) := xor (s x) (s y) = xor (s u) (s v)

/- A check with u=v is the ordinary two-contact condition. -/
omit [Fintype V] in
theorem four (t : Balanced G w U) (ne : U.Nonempty) (p : Involutive τ)
    {Q : Finset ℕ} (cl : ∀ c ∈ Q, τ c ∈ Q) {H : V → Finset V}
    (cap : ∀ x ∈ U, degIn G U x + #(H x) ≤ #Q) (col : ∀ y, g y ∈ Q)
    (good : ListCol G U (leftOver Q H g)) (a : V → Bool)
    (next : ListCol G U (leftOver Q H (shift τ g a))) :
    (∀ s, ListCol G U (leftOver Q H (shift τ g s))) ∨
    ∃ x y u v, touches U H x ∧ touches U H y ∧ touches U H u ∧ touches U H v ∧
      check4 x y u v a ∧
      ∀ s, check4 x y u v s → ListCol G U (leftOver Q H (shift τ g s)) := by
  rcases protect t ne p cl cap col good with all|⟨x,y,l,r,_,h⟩
  · exact .inl all
  by_cases e : a x = a y
  · exact .inr ⟨x,y,x,x,l,r,l,l,by simp [check4,e],fun s b => h s (by simpa [check4] using b)⟩
  have ca (y) : shift τ g a y ∈ Q := by
    unfold shift
    split
    · exact cl _ (col _)
    exact col _
  rcases protect t ne p cl cap ca next with all|⟨u,v,m,n,_,k⟩
  · left
    intro s
    rw [← twice p g a s]
    exact all _
  right
  have back (s : V → Bool) (d : xor (s u) (s v) = xor (a u) (a v)) :
      ListCol G U (leftOver Q H (shift τ g s)) := by
    rw [← twice p g a s]
    apply k
    exact (show ∀ w x y z : Bool, xor y z = xor w x → xor w y = xor x z by decide)
      _ _ _ _ d
  by_cases z : a u = a v
  · exact ⟨u,v,u,u,m,n,m,m,by simp [check4,z],fun s b =>
      back s (by simpa [check4,z] using b)⟩
  have nz : ∀ s t : Bool, s ≠ t → xor s t = true := by decide
  refine ⟨x,y,u,v,l,r,m,n,(nz _ _ e).trans (nz _ _ z).symm,fun s b => ?_⟩
  by_cases w : s x = s y
  · exact h s w
  exact back s (b.symm.trans ((nz _ _ w).trans (nz _ _ z).symm))

def Guard (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → ℕ) (τ : ℕ → ℕ)
    (U : Finset V) (q : (V → Bool) → Prop) :=
  (q = (fun _ => True) ∨
    ∃ x y u v, touches U (anchors G (highs G)) x ∧ touches U (anchors G (highs G)) y ∧
      touches U (anchors G (highs G)) u ∧ touches U (anchors G (highs G)) v ∧ q = check4 x y u v) ∧
  ∀ s, q s → ListCol G U (lists G (shift τ g s))

theorem exactGuard (cap : Cap G) (m : U ∈ pieces G) (p : Involutive τ)
    (cl : ∀ c < 4, τ c < 4) (col : ∀ y, g y < 4)
    (good : ListCol G U (lists G g)) (s : V → Bool) :
    ListCol G U (lists G (shift τ g s)) ↔ ∃ q, Guard G g τ U q ∧ q s := by
  refine ⟨fun a => ?_,fun ⟨_,q,b⟩ => q.2 _ b⟩
  have ne : U.Nonempty := by
    obtain ⟨r,_,rfl⟩ := mem_image.mp m
    exact ⟨r,inRegion.mpr .refl⟩
  have size : ∀ x ∈ U, degIn G U x + #(anchors G (highs G) x) ≤ #(range 4) := by
    intro x l
    obtain ⟨e,z⟩ := splitDegree m l
    have n : G.degree x ≠ 5 := fun h => (mem_sdiff.mp z).2 (mem_filter.mpr ⟨mem_univ x,h⟩)
    have := cap x
    rw [card_range]
    change degIn G U x + degIn G (highs G) x ≤ 4
    omega
  rcases four (allBalanced m) ne p (Q := range 4)
    (fun c l => mem_range.mpr (cl c (mem_range.mp l))) size (fun y => mem_range.mpr (col y))
    good s a with h|⟨x,y,u,v,a,b,c,d,e,t⟩
  · exact ⟨_,⟨Or.inl rfl,fun z _ => h z⟩,trivial⟩
  exact ⟨_,⟨Or.inr ⟨x,y,u,v,a,b,c,d,rfl⟩,t⟩,e⟩

/-- Implication by all choices of linear checks is equivalent to implication
by actual simultaneous extendability on the retained components. -/
theorem forcedAgreement (cap : Cap G) {S : Finset (Finset V)} (sub : S ⊆ pieces G)
    (p : Involutive τ) (cl : ∀ c < 4, τ c < 4) (col : ∀ y, g y < 4)
    (ok : ∀ W ∈ S, ListCol G W (lists G g)) (x y : V) :
    (∀ s : V → Bool, Paint G (shift τ g s) →
      (∀ W ∈ S, ListCol G W (lists G (shift τ g s))) → s x = s y) ↔
    (∀ q : Finset V → (V → Bool) → Prop, (∀ W ∈ S, Guard G g τ W (q W)) →
      ∀ s : V → Bool, Paint G (shift τ g s) → (∀ W ∈ S, q W s) → s x = s y) := by
  constructor
  · exact fun h q limits s a b => h s a fun W m => (limits W m).2 s (b W m)
  intro h s a b
  have each (W : Finset V) : ∃ q, W ∈ S → Guard G g τ W q ∧ q s := by
    by_cases l : W ∈ S
    · obtain ⟨r,t⟩ := (exactGuard cap (sub l) p cl col (ok W l) s).mp (b W l)
      exact ⟨r,fun _ => t⟩
    exact ⟨fun _ => True,fun m => (l m).elim⟩
  choose q d using each
  exact h q (fun W m => (d W m).1) s a (fun W m => (d W m).2)

end Reopen.Door.Clear.Tri.Signed.Binary
open Reopen.Door.Clear.Tri.Signed.Binary
#print axioms four
#print axioms exactGuard
#print axioms forcedAgreement
