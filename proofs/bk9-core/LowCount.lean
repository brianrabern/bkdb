import LowLeaf

/-! Count low boundary edges instead of rows. -/
namespace Reopen.Door.Clear.LowEdge
open Finset Function Joint SimpleGraph
open scoped Classical
variable {W Q : Type} {B : Net W Q} {f g h : State W} {q r : Q}
  {x y z : W} {s t u : Slot} {a b i : C} {n : ℕ} {L : SimpleGraph W}

variable [Fintype W]

noncomputable def piece (L : SimpleGraph W) (x : W) := univ.filter (L.Reachable x)
noncomputable def reached (B : Net W Q) (L : SimpleGraph W) (f : State W) :=
  univ.filter fun x => ∃ n g, Run B L f n g x

theorem inside : y ∈ piece L x ↔ L.Reachable x y := by simp [piece]

variable [DecidableRel L.Adj]
noncomputable def weight (L : SimpleGraph W) [DecidableRel L.Adj] (x : W) := 4 - L.degree x

structure Shape (L : SimpleGraph W) [DecidableRel L.Adj] : Prop where
  four : ∀ x, 4 ≤ ∑ v ∈ piece L x, weight L v
  small : ∀ x y, L.Reachable x y → x ≠ y → ¬L.Adj x y →
    (∑ v ∈ piece L x, weight L v) < 8 → Leaf L x y ∨ Leaf L y x

variable [Fintype Q]

noncomputable def active (B : Net W Q) (L : SimpleGraph W) (f : State W) :=
  univ.filter fun q => ∃ x ∈ reached B L f, Meets B q x

omit [Fintype Q] [DecidableRel L.Adj] in
noncomputable def arrival (m : q ∈ active B L f) : First B L f q := by
  have seen : ∃ n, ∃ g s, Run B L f n g (B q s) := by
    obtain ⟨x,t,s,rfl⟩ := (mem_filter.mp m).2
    obtain ⟨n,g,w⟩ := (mem_filter.mp t).2
    exact ⟨n,g,s,w⟩
  let h := Nat.find_spec seen
  exact ⟨Nat.find seen,h.choose,h.choose_spec.choose,h.choose_spec.choose_spec,
    fun k g s w => Nat.find_min' seen ⟨g,s,w⟩⟩

theorem sweep (H : Trap B L f) (m : x ∈ reached B L f) : piece L x ⊆ reached B L f := by
  intro y e
  rw [inside,reachable_iff_reflTransGen] at e
  induction e with
  | refl => exact m
  | tail _ adj ih =>
    obtain ⟨n,g,p⟩ := (mem_filter.mp ih).2
    obtain ⟨a,v⟩ := (distinct H (p.atHole H)).color _ adj
    have r := walk H (p.atHole H) adj v
    exact mem_filter.mpr ⟨mem_univ _,_,_,.step p _ a r v (fun q no =>
      (no ((distinct H (p.atHole H)).pass _ adj _ v q)).elim)⟩

theorem total (H : Trap B L f) :
    ∑ q ∈ active B L f, #((reached B L f).filter (Meets B q)) =
      ∑ x ∈ reached B L f, weight L x := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x m
  have eq : (active B L f).filter (fun q => Meets B q x) = univ.filter (fun q => Meets B q x) := by
    ext q
    simp only [mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
    exact fun e => mem_filter.mpr ⟨mem_univ _,x,m,e⟩
  obtain ⟨_,_,p⟩ := (mem_filter.mp m).2
  have := (distinct H (p.atHole H)).full
  rw [← card_filter,eq]
  change deg B x = 4 - L.degree x
  omega

noncomputable def claim (A : First B L f q) :=
  univ.filter fun x => ∃ t, Paid A t ∧ L.Reachable (B q t) x

omit [Fintype Q] [DecidableRel L.Adj] in
theorem part (A : First B L f q) (e : Paid A t) : piece L (B q t) ⊆ claim A :=
  fun _ w => mem_filter.mpr ⟨mem_univ _,t,e,inside.mp w⟩

theorem balance (H : Trap B L f) (D : Shape L) (A : First B L f q) :
    #((reached B L f).filter (Meets B q)) ≤ ∑ v ∈ claim A, weight L v := by
  have cover : (reached B L f).filter (Meets B q) ⊆ (openSlots (view B f q)).image (B q) := by
    intro x h
    obtain ⟨z,s,e⟩ := mem_filter.mp h
    obtain ⟨n,g,w⟩ := (mem_filter.mp z).2
    exact mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,w.openAt H e⟩,e⟩
  apply ((card_le_card cover).trans card_image_le).trans
  rcases price H A with ⟨t,e,le⟩|⟨t,u,a,e,m,d,⟨π,k,j,p⟩,st,su⟩
  · exact le.trans ((D.four _).trans (sum_le_sum_of_subset (part A e)))
  apply le_trans (show #(openSlots (view B f q)) ≤ 8 by simpa [Slot,C] using card_le_univ (openSlots (view B f q)))
  by_cases r : L.Reachable (B q t) (B q u)
  · apply le_trans _ (sum_le_sum_of_subset (part A e))
    by_contra! small
    have ne := (H.simple q).ne (show t ≠ u from fun h => d (congrArg Prod.fst h))
    have off : ¬L.Adj (B q t) (B q u) := fun adj => H.good.proper adj a st.1 su.1
    rcases D.small _ _ r ne off small with l|l
    · exact noLeaf H A e m d k j p st su l
    exact noLeaf H A m e d.symm k j p su st l
  apply le_trans _ (sum_le_sum_of_subset (union_subset (part A e) (part A m)))
  rw [sum_union (disjoint_left.mpr fun _ h l => r ((inside.mp h).trans (inside.mp l).symm))]
  exact Nat.add_le_add (D.four _) (D.four _)

theorem full (H : Trap B L f) (D : Shape L) (x : W) : f x ≠ none := by
  intro blank
  let A := active B L f
  let Y := fun q => if m : q ∈ A then claim (arrival m) else ∅
  have fresh (q) (m : q ∈ A) (r) (l : r ∈ A) (ne : r ≠ q)
      (le : (arrival m).age ≤ (arrival l).age) : Disjoint (Y q) (Y r) := by
    simp only [Y,dite_eq_left m,dite_eq_left l]
    refine disjoint_left.mpr fun y h k => ?_
    obtain ⟨t,e,w⟩ := (mem_filter.mp h).2
    obtain ⟨u,b,z⟩ := (mem_filter.mp k).2
    exact separate H _ _ ne le e b (w.trans z.symm)
  have dis : (↑A : Set Q).PairwiseDisjoint Y := by
    intro q m r l ne
    rcases le_total (arrival m).age (arrival l).age with h|h
    · exact fresh q m r l (Ne.symm ne) h
    exact (fresh r l q m ne h).symm
  have outside : Disjoint (piece L x) (A.biUnion Y) := by
    refine disjoint_left.mpr fun y d m => ?_
    obtain ⟨q,h,k⟩ := mem_biUnion.mp m
    simp only [Y,dite_eq_left h] at k
    obtain ⟨t,e,w⟩ := (mem_filter.mp k).2
    obtain ⟨u,c,p⟩ := e.2
    exact p.far H ⟨H.good,rfl,blank⟩ ((inside.mp d).trans w.symm)
  have sub : piece L x ∪ A.biUnion Y ⊆ reached B L f := by
    apply union_subset (sweep H (mem_filter.mpr ⟨mem_univ _,_,_,.start x blank⟩))
    intro y m
    obtain ⟨q,h,k⟩ := mem_biUnion.mp m
    simp only [Y,dite_eq_left h] at k
    obtain ⟨t,e,w⟩ := (mem_filter.mp k).2
    obtain ⟨_,_,_,p⟩ := issue H _ e
    exact sweep H (mem_filter.mpr ⟨mem_univ _,_,_,p⟩) (inside.mpr w)
  have upper := sum_le_sum_of_subset (f := weight L) sub
  rw [sum_union outside,sum_biUnion dis,← total H] at upper
  have lower : ∑ q ∈ A, #((reached B L f).filter (Meets B q)) ≤
      ∑ q ∈ A, ∑ v ∈ Y q, weight L v := by
    apply sum_le_sum
    intro q m
    simp only [Y,dite_eq_left m]
    exact balance H D _
  have := D.four x
  unfold A at *
  omega

theorem colorable (B : Net W Q) (S : Simple B) (cap : ∀ x, deg B x + L.degree x ≤ 4)
    (D : Shape L) :
    ∃ c p, Good B c p ∧ (∀ x y, L.Adj x y → c x ≠ c y) ∧ Dry B (fun x => some (c x)) := by
  let f : State W := fun _ => none
  have F : Ready B L f := by
    refine ⟨⟨fun q => ⟨id,injective_id,fun s => by simp [view,f]⟩,?_⟩,by simp [Proper,f]⟩
    rintro q ⟨i,a,w⟩
    obtain ⟨j,ne⟩ := exists_ne i
    have := w j ne false
    simp [view,f] at this
  have existsReady : ∃ n, ∃ g, Ready B L g ∧ #(holes g) = n := ⟨_,_,F,rfl⟩
  obtain ⟨g,v,eq⟩ := Nat.find_spec existsReady
  have H : Trap B L g :=
    ⟨S,cap,v,fun h l => eq.symm ▸ Nat.find_min' existsReady ⟨h,l,rfl⟩⟩
  choose c hc using fun x => Option.ne_none_iff_exists'.mp (full H D x)
  choose p hp using v.live
  refine ⟨c,p,⟨fun q => (hp q).1,fun q s e => ?_⟩,?_,?_⟩
  · exact (hp q).2 s ((hc _).trans (congrArg some e))
  · exact fun x y e h => v.proper e (c x) (hc x) ((hc y).trans (congrArg some h.symm))
  rw [← show g = fun x => some (c x) from funext hc]
  exact v.dry

end Reopen.Door.Clear.LowEdge
