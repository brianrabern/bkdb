import SwingHall
import PairRows

/-! # Comparing rows in one block

The original high graph can have maximum degree three if
we can find four rows in each component. Three suffice if the
maximum degree is two.
-/
namespace ThreeEdges.Slots
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest
open ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {n : ℕ} {V T : Type} [Fintype V] [Fintype T] [DecidableEq V] {H : Finset V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : T → Fin (n+2) → Finset V}

omit [Fintype V] [Fintype T] [DecidableRel G.Adj] in
theorem Reservation.place (r : Reservation G H R) (z : T × Bool → V) :
    ∃ L : Layout G H T, L.tail = r.tail ∧ L.target = z := by
  classical
  have mate (e : ↥(oldPairs G H)) : ∃ v, e.val = {(r.old e).1,v} ∧
      G.Adj (r.old e).1 v := by
    obtain ⟨_,two,cl⟩ := old_iff.mp e.property
    have a := r.in_old e
    obtain ⟨v,h⟩ := card_eq_one.mp (show (e.val.erase (r.old e).1).card = 1 by
      rw [card_erase_of_mem a,two])
    obtain ⟨ne,b⟩ := mem_erase.mp (h.ge (mem_singleton_self v))
    exact ⟨v,by rw [← h,insert_erase a],cl _ a _ b ne.symm⟩
  choose y h using mate
  let f : Head V := fun s => if m : ∃ e, r.old e = s then y m.choose else s.1
  have eq (e) : f (r.old e) = y e := by
    have m : ∃ d, r.old d = r.old e := ⟨e,rfl⟩
    unfold f
    rw [dite_eq_left m,r.old_inj m.choose_spec]
  refine ⟨⟨r.tail,r.inj,z,f,?_,?_⟩,rfl,rfl⟩
  · intro s _
    by_cases a : ∃ e, r.old e = s
    · obtain ⟨e,rfl⟩ := a
      exact Or.inr (by rw [eq];exact (h e).2)
    exact Or.inl (dite_eq_right a)
  intro x a w b g
  have mem : ({x,w} : Finset V) ∈ oldPairs G H := by
    refine old_iff.mpr ⟨insert_subset a (singleton_subset_iff.mpr b),card_pair g.ne,?_⟩
    intro i l j m n
    simp only [mem_insert,mem_singleton] at l m
    rcases l with rfl|rfl <;> rcases m with rfl|rfl <;> first | contradiction | exact g | exact g.symm
  let e : ↥(oldPairs G H) := ⟨_,mem⟩
  refine ⟨r.old e,fun ⟨p,m⟩ => r.free e p m.symm,?_⟩
  rw [eq]
  have t : ({x,w} : Finset V) = {(r.old e).1,y e} := (h e).1
  have a1 := t.ge (mem_insert_self ..)
  have a2 := t.ge (mem_insert_of_mem (mem_singleton_self _))
  have n := (h e).2.ne
  simp only [mem_insert,mem_singleton] at a1 a2
  rcases a1 with a|a <;> rcases a2 with b|b
  · exact (n (a.trans b.symm)).elim
  · exact .inl ⟨a,b⟩
  · exact .inr ⟨a,b⟩
  exact (n (a.trans b.symm)).elim

theorem compare_rows
    (three : ∀ x ∈ H, degIn G H x ≤ 3)
    (sub : ∀ t i, R t i ⊆ H) (size : ∀ t i, (R t i).card = 2)
    (dis : ∀ t i j, i ≠ j → Disjoint (R t i) (R t j))
    (cap : traffic G H R) :
    ∃ c : V → ℕ, (∀ x ∈ H, c x < 4) ∧
      (∀ x ∈ H, ∀ y ∈ H, G.Adj x y → c x ≠ c y) ∧
      ∀ t, ¬∀ i j, (R t i).image c = (R t j).image c := by
  classical
  obtain ⟨r⟩ := reserve sub size cap
  let x (t) (i) := (r.tail (t,i)).1
  have hit (t i) : x t i ∈ R t (r.row t i) := r.hit (t,i)
  have mate (t i) : ∃ y, R t (r.row t i) = {x t i,y} := by
    obtain ⟨y,h⟩ := card_eq_one.mp (show ((R t (r.row t i)).erase (x t i)).card = 1 by
      rw [card_erase_of_mem (hit t i),size])
    exact ⟨y,by rw [← h,insert_erase (hit t i)]⟩
  choose y eq using mate
  obtain ⟨L,a,b⟩ := r.place (fun p => y p.1 (!p.2))
  obtain ⟨c,bound,ok,p⟩ := L.satisfy three
  refine ⟨c,bound,ok,fun t same => ?_⟩
  obtain ⟨i,h⟩ := p t
  rw [a,b] at h
  have d := dis t (r.row t (!i)) (r.row t i)
    (fun n => (Bool.not_eq_self i).mp (r.diff t n))
  have m := mem_image_of_mem c (hit t i)
  rw [same (r.row t i) (r.row t (!i))] at m
  obtain ⟨z,u,v⟩ := mem_image.mp m
  apply h z (sub _ _ u) (sub _ _ (hit t i)) (fun n => Finset.disjoint_left.mp d u (n.symm ▸ hit t i)) _ v
  rw [eq] at u
  exact (mem_insert.mp u).imp_right mem_singleton.mp


open ThreeEdges.Rotate ThreeEdges.Cut

variable {S L D : Finset V}

/-- Disjoint pairs in the interior of one block. -/
def Rows (n : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) :=
  ∃ B ⊆ D, TwoConnOn G B ∧ ∃ v : Fin (n+2) → V,
    (∀ i, v i ∈ inside G D B) ∧ (∀ i, degIn G H (v i) = 2) ∧
      ∀ i j, i ≠ j → Disjoint (anchors G H (v i)) (anchors G H (v j))

theorem colour_rows_with (ls : L ⊆ lo G S)
    (three : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 3)
    (budget : ∀ x ∈ S \ L, (n+2) * degIn G (S \ L) x + 2 * degIn G L x ≤ 4 * (n+2))
    (rows : ∀ D, Component G L D → Rows n G (S \ L) D) : ColOn G S 4 := by
  classical
  let H := S \ L
  let J := Row G L
  choose B u conn v member size dis using fun t : J => rows t.val t.property
  let P (t : J) (i) := anchors G H (v t i)
  have inc (t i) : P t i ⊆ H := filter_subset ..
  have load : traffic G H P := by
    intro x a
    have le (t : J) : (∑ i, if x ∈ P t i then 1 else 0) ≤ degIn G t.val x := by
      rw [← card_filter]
      let A := univ.filter fun i => x ∈ P t i
      have one : A.card ≤ 1 := card_le_one.mpr fun i m j n => by
        by_contra ne
        exact Finset.disjoint_left.mp (dis t _ _ ne) (mem_filter.mp m).2 (mem_filter.mp n).2
      rcases A.eq_empty_or_nonempty with e|⟨i,m⟩
      · exact (card_eq_zero.mpr e).le.trans (Nat.zero_le _)
      exact one.trans (degIn_pos_iff.mpr ⟨_,u t (mem_filter.mp (member t i)).1,
        (mem_anchors.mp (mem_filter.mp m).2).2.symm⟩)
    have h := (sum_le_sum (s := univ) (fun t _ => le t)).trans (contact_sum x)
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) _).trans (budget x a)
  obtain ⟨c,k,ok,diff⟩ := compare_rows three inc size dis load
  have finish : ListCol G L (residual G S L c) := by
    apply list_components
    intro D d
    by_contra no
    let t : J := ⟨D,d⟩
    have pos : (B t).Nonempty := ⟨_,(mem_filter.mp (member t 0)).1⟩
    let F := residual G S L c
    have enough (w) (a : w ∈ D) : degIn G D w ≤ (F w).card := by
      rw [d.degree a]
      exact residual_degree ls c w (d.sub a)
    obtain ⟨g,r,p⟩ := listCol_sdiff d.conn (u t) pos enough
    have bad : ¬ListCol G (B t) (left G D (B t) F g) := fun m => no (glue r p m)
    obtain ⟨A,h⟩ := lists_equal (conn t) pos
      (fun w a => card_left (u t) g (enough _ (u t a))) bad
    have same (i) : (P t i).image c = range 4 \ A := by
      obtain ⟨a,e⟩ := mem_filter.mp (member t i)
      have s : F (v t i) = A := by simpa [GallaiForest.left,e] using (h _ a).1
      have bound : (P t i).image c ⊆ range 4 := image_subset_iff.mpr
        (fun x m => mem_range.mpr (k _ (inc _ _ m)))
      rw [← s]
      exact (Finset.sdiff_sdiff_eq_self bound).symm
    exact diff t (fun i j => (same i).trans (same j).symm)
  obtain ⟨g,a,b⟩ := glue (fun x m => mem_range.mpr (k x m)) ok finish
  exact ⟨g,fun _ m => mem_range.mp (a _ m),b⟩

theorem three_rows (ls : L ⊆ lo G S)
    (cap : ∀ x ∈ S, degIn G S x ≤ 5) (two : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 2)
    (rows : ∀ D, Component G L D → Rows 1 G (S \ L) D) : ColOn G S 4 := by
  refine colour_rows_with ls (fun x m => (two _ m).trans (by decide)) ?_ rows
  intro x a
  have := cap x (mem_sdiff.mp a).1
  have := degrees ls x
  have := two x a
  omega

theorem four_rows (ls : L ⊆ lo G S)
    (cap : ∀ x ∈ S, degIn G S x ≤ 5) (three : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 3)
    (rows : ∀ D, Component G L D → Rows 2 G (S \ L) D) : ColOn G S 4 := by
  refine colour_rows_with ls three ?_ rows
  intro x a
  have := cap x (mem_sdiff.mp a).1
  have := degrees ls x
  have := three x a
  omega

theorem missing (m : Core G S) (two : ∀ x ∈ hi G S, degIn G (hi G S) x ≤ 2) :
    ∃ D, Component G (lo G S) D ∧ ¬Rows 1 G (hi G S) D := by
  by_contra! h
  exact m.crit.bad (three_rows Subset.rfl m.degree two h)

theorem missing_four (m : Core G S) :
    ∃ D, Component G (lo G S) D ∧ ¬Rows 2 G (hi G S) D := by
  by_contra! h
  exact m.crit.bad (four_rows Subset.rfl m.degree (fun _ => high_ceiling m) h)

end ThreeEdges.Slots
