import SixDoors

/-! From static local constraints to a board of moving blanks.
A partial assignment with blank i has to admit an extension separately
at each constraint. The extensions need not agree with one another. -/
namespace SixDoors
open Finset Function
variable {V Q : Type*} [DecidableEq V]

structure Rules (V Q : Type*) [DecidableEq V] where
  incident : V → Finset Q
  palette : V → Finset Color
  avail : ∀ i, (palette i).Nonempty
  degree : ∀ i, (incident i).card ≤ (palette i).card
  bad : Q → (V → Color) → Prop
  outside : ∀ {i q}, q ∉ incident i → ∀ f b, bad q (update f i b) ↔ bad q f
  thin : ∀ {i q f a b}, (∃ t, ¬ bad q (update f i t)) →
    bad q (update f i a) → bad q (update f i b) → a = b
  arc : V → Q → V → Prop
  can : V → Q → V → Prop
  valid : ∀ {i q j}, arc i q j → can i q j
  ends : ∀ {i q j}, can i q j → q ∈ incident i ∧ q ∈ incident j ∧ i ≠ j
  release : ∀ {i q j}, can i q j → ∀ f, bad q f → ∃ t, ¬ bad q (update f j t)

namespace Rules
variable (R : Rules V Q)

def hole (i) (f : V → Color) :=
  (∀ j, j ≠ i → f j ∈ R.palette j) ∧ ∀ q, ∃ b, ¬ R.bad q (update f i b)

structure Critical : Prop where
  no : ∀ f, (∀ j, f j ∈ R.palette j) → ∃ q, R.bad q f
  start : ∀ i, ∃ f, R.hole i f

noncomputable def block (i : V) (q : Q) (f : V → Color) : Color := by
  classical
  exact if h : ∃ b, R.bad q (update f i b) then h.choose else 0

variable {R} (h : R.Critical)

theorem value {i q f b} (live : R.hole i f) (bad : R.bad q (update f i b)) :
    R.block i q f = b := by
  have e : ∃ t, R.bad q (update f i t) := ⟨b,bad⟩
  unfold block
  rw [dite_eq_left e]
  exact R.thin (live.2 q) e.choose_spec bad

include h
theorem full {i f} (live : R.hole i f) (b) (mb : b ∈ R.palette i) :
    ∃ q ∈ R.incident i, R.bad q (update f i b) := by
  obtain ⟨q,bad⟩ := h.no (update f i b) (by
    intro j
    by_cases e : j = i
    · subst j; rwa [update_self]
    rw [update_of_ne e]; exact live.1 j e)
  refine ⟨q,?_,bad⟩
  by_contra miss
  obtain ⟨t,ok⟩ := live.2 q
  exact ok ((R.outside miss f t).mpr ((R.outside miss f b).mp bad))

theorem covered {i f} (live : R.hole i f) :
    R.palette i ⊆ (R.incident i).image (fun q => R.block i q f) := by
  intro b mb
  obtain ⟨q,m,bad⟩ := full h live b mb
  exact mem_image.mpr ⟨q,m,value live bad⟩

theorem unique {i f} (live : R.hole i f) :
    Set.InjOn (fun q => R.block i q f) (R.incident i) :=
  card_image_iff.mp (le_antisymm card_image_le
    ((R.degree i).trans (card_le_card (covered h live))))

theorem allowed {i q f} (live : R.hole i f) (m : q ∈ R.incident i) :
    R.block i q f ∈ R.palette i := by
  rw [eq_of_subset_of_card_le (covered h live) (card_image_le.trans (R.degree i))]
  exact mem_image.mpr ⟨q,m,rfl⟩

theorem forced {i q f} (live : R.hole i f) (m : q ∈ R.incident i) :
    R.bad q (update f i (R.block i q f)) := by
  obtain ⟨p,n,bad⟩ := full h live (R.block i q f) (allowed h live m)
  rwa [unique h live n m (value live bad)] at bad

noncomputable def board (h : R.Critical) : Board V Q where
  palette := R.palette
  avail := R.avail
  live := R.hole
  atRow i q := q ∈ R.incident i
  block := R.block
  arc := R.arc
  can := R.can
  start := h.start
  full := fun live b mb => by
    obtain ⟨q,m,bad⟩ := full h live b mb
    exact ⟨q,m,value live bad⟩
  diff := fun live _m _n => unique h live _m _n
  valid := R.valid
  ends := R.ends
  move := by
    intro i q j f e live
    have bad := forced h live (R.ends e).1
    let g := update f i (R.block i q f)
    have hj : R.hole j g := by
      constructor
      · intro v _
        by_cases vi : v = i
        · subst v; unfold g; rw [update_self]; exact allowed h live (R.ends e).1
        unfold g; rw [update_of_ne vi]; exact live.1 v vi
      intro p
      by_cases pq : p = q
      · subst p
        exact R.release e g bad
      refine ⟨g j,?_⟩
      rw [update_eq_self]
      intro wrong
      by_cases m : p ∈ R.incident i
      · exact pq (unique h live m (R.ends e).1 (value live wrong))
      obtain ⟨t,ok⟩ := live.2 p
      exact ok ((R.outside m f t).mpr ((R.outside m f _).mp wrong))
    refine ⟨hj,value hj ?_⟩
    have eq : g j = f j := update_of_ne (R.ends e).2.2.symm _ _
    rw [← eq,update_eq_self]
    exact bad

/-- Local hypotheses on *complete forbidden assignments*, independent of
the rest of the graph. T is the set of singly used ports' readers. -/
structure Star (R : Rules V Q) (q : Q) (T : Set V) : Prop where
  two : ∃ a ∈ T, ∃ b ∈ T, a ≠ b
  touches : ∀ i ∈ T, q ∈ R.incident i
  arcs : ∀ i, q ∈ R.incident i → ∀ j, R.arc i q j ↔ j ∈ T ∧ i ≠ j
  agree : ∀ i, q ∈ R.incident i → ∀ f, R.bad q f → (∃ t, ¬ R.bad q (update f i t)) →
    ∀ j ∈ T, f j = f i
  guard : ∀ i ∈ T, (∃ a ∈ T, ∃ b ∈ T, i ≠ a ∧ i ≠ b ∧ a ≠ b) ∨
    ∃ a b, q ∈ R.incident a ∧ a ∉ T ∧ q ∈ R.incident b ∧ b ∉ T ∧
      ∀ f, R.bad q f → f i = f a ∨ f i = f b

/-- X is one port pair and Y consists of the other two. -/
structure Pair (R : Rules V Q) (q : Q) (i j : V) (Y : Set V) : Prop where
  link : R.arc i q j ∧ R.arc j q i
  dis : ∀ x ∈ ({i,j} : Set V), x ∉ Y
  cross : ∀ x ∈ ({i,j} : Set V), ∀ y ∈ Y, R.can x q y
  stay : ∀ y ∈ Y, ∀ z, R.arc y q z → z ∈ Y
  guard : ∃ a ∈ Y, ∃ b ∈ Y, ∀ f, R.bad q f → f i = f a ∨ f i = f b
  determine : ∀ x ∈ ({i,j} : Set V), ∀ y ∈ Y, ∀ f g, R.bad q f → R.bad q g →
    (∀ v ∈ ({i,j} : Set V) ∪ Y, v ≠ x → v ≠ y → g v = f v) → g y = f y

theorem singles {q T} (s : R.Star q T) : Singles (board h) q T := by
  refine ⟨s.two,s.touches,s.arcs,?_,?_⟩
  · intro i m f hf j mj ne
    have g := forced h hf m
    obtain ⟨b,ok⟩ := hf.2 q
    have e := s.agree i m _ g ⟨b,by rwa [update_idem]⟩ j mj
    rw [update_self,update_of_ne ne.symm] at e
    exact e
  intro i m
  rcases s.guard i m with many|⟨a,b,ma,na,mb,nb,g⟩
  · exact .inl many
  refine .inr ⟨a,b,ma,na,mb,nb,?_⟩
  intro f hf
  have e := g _ (forced h hf (s.touches i m))
  rw [update_self,update_of_ne (show a ≠ i by rintro rfl; contradiction),
    update_of_ne (show b ≠ i by rintro rfl; contradiction)] at e
  exact e

theorem paired {q i j Y} (p : R.Pair q i j Y) :
    Barrier (board h) q {i,j} Y ∧
    ∃ a ∈ Y, ∃ b ∈ Y, ∀ f, (board h).live i f →
      (board h).block i q f = f a ∨ (board h).block i q f = f b := by
  constructor
  · refine ⟨p.dis,p.cross,p.stay,?_⟩
    intro x mx y my f g hf hg eq
    have e := p.cross _ mx _ my
    have touch := (R.ends e).1
    have k := p.determine x mx y my _ _ (forced h hf touch) (forced h hg touch)
      (fun v mv vx vy => by rw [update_of_ne vx,update_of_ne vx,eq v mv vx vy])
    rw [update_of_ne (R.ends e).2.2.symm,update_of_ne (R.ends e).2.2.symm] at k
    exact k
  obtain ⟨a,ma,b,mb,g⟩ := p.guard
  refine ⟨a,ma,b,mb,fun f hf => ?_⟩
  have ni := p.dis i (by simp)
  have e := g _ (forced h hf (R.ends (R.valid p.link.1)).1)
  rw [update_self,update_of_ne (show a ≠ i by rintro rfl; contradiction),
    update_of_ne (show b ≠ i by rintro rfl; contradiction)] at e
  exact e

theorem no_critical [Fintype V] [Nonempty V]
    (few : SparseShort (board h))
    (forms : ∀ q, (∃ T, R.Star q T) ∨
      ∀ i, q ∈ R.incident i → ∃ j Y, R.Pair q i j Y) : False := by
  refine impossible (board h) ?_ few
  intro q
  rcases forms q with ⟨T,s⟩|p
  · exact .inl ⟨T,singles h s⟩
  right
  intro i m
  obtain ⟨j,Y,d⟩ := p i m
  exact ⟨j,d.link.1,d.link.2,Y,paired h d⟩

#print axioms board
#print axioms no_critical
end Rules
end SixDoors
