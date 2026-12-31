import BoundarySources

/-! # A low component silent at every port must have a leaf -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

theorem extend_block (p : Component G Ll P) (e : EndBlock G P B v)
    (b : Balanced G w B) :
    ∃ u, Balanced G u P ∧ (∀ y ∈ B, u y = w y) ∧ (w v = 0 → ∀ y ∉ B, u y = 0) := by
  let C := P \ B.erase v
  have t : SplitAt G P B C v := by
    constructor
    · ext x
      have s := e.subset (x := x)
      simp only [C,mem_union,mem_sdiff,mem_erase]
      grind
    · ext x
      have i := e.mem
      have j := e.subset e.mem
      simp only [C,mem_inter,mem_sdiff,mem_erase,mem_singleton]
      grind
    · exact e.closed
    intro x i n y j a
    refine mem_sdiff.mpr ⟨j,fun k => ?_⟩
    obtain ⟨l,h⟩ := mem_erase.mp k
    exact (mem_sdiff.mp i).2 (mem_erase.mpr ⟨n,e.closed _ h l _ (mem_sdiff.mp i).1 a.symm⟩)
  obtain ⟨g,h,k,_⟩ := rooted (t.rev.conn p.conn) ⟨_,t.rev.mem⟩ v t.rev.mem
  let u y := if y ∈ B then w y else w v * g y
  have l (y) (j : y ∈ B) : u y = w y := ite_eq_left j
  refine ⟨u,.cut t (b.rescale u 1 (by simpa using l)) (h.rescale u (w v) ?_),l,fun h => (fun y n => by simp [u,n,h])⟩
  intro y j
  by_cases a : y ∈ B
  · have r := mem_inter.mpr ⟨a,j⟩
    rw [t.meet,mem_singleton] at r
    rw [l y a,r,k,mul_one]
  exact ite_eq_right a

theorem silent_leaf (crit : CriticalOn G S) (big : (Hh).Nonempty) (p : Component G Ll P)
    (silent : ∀ x ∈ ports G Hh P, ¬Responsive G P x ∧ degIn G P x ≤ 2) :
    ∃ v ∈ P, degIn G Hh v = 3 := by
  obtain ⟨u,i⟩ := big
  have large : 2 ≤ P.card := by
    by_contra! n
    obtain ⟨x,h⟩ := p.nonempty
    have eq : {x} = P := eq_of_subset_of_card_le (singleton_subset_iff.mpr h) (by simp; omega)
    have ix : x ∈ Ll := p.sub h
    have z : degIn G Ll x = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y j
      obtain ⟨k,g⟩ := mem_anchors.mp j
      have r := p.closed _ h _ k g
      rw [← eq,mem_singleton] at r
      exact g.ne r.symm
    have l := part (G := G) (S := S) x
    rw [z,(mem_filter.mp ix).2] at l
    obtain ⟨y,j,a⟩ := degIn_pos_iff.mp (show 0 < degIn G Hh x by omega)
    have r := silent y (mem_filter.mpr ⟨j,degIn_pos_iff.mpr ⟨x,h,a.symm⟩⟩)
    apply r.1
    refine ⟨fun _ => 1,eq ▸ Balanced.point _,?_⟩
    simp [weight,← eq,a]
  obtain ⟨B,v,e⟩ : ∃ B v, EndBlock G P B v := by
    by_cases t : TwoConnOn G P
    · obtain ⟨v,j⟩ := p.nonempty
      exact ⟨P,v,Subset.rfl,large,t,j,fun _ _ _ _ h _ => h⟩
    obtain ⟨B,v,_,_,e,_⟩ := exists_two_endBlocks p.conn t
    exact ⟨B,v,e⟩
  have fresh : ∃ x ∈ B, x ≠ v ∧ ∃ y ∈ Hh, G.Adj x y := by
    by_contra! no
    obtain ⟨x,j,n⟩ := exists_mem_ne (show 1 < B.card from e.two_le) v
    have stuck (y) (h : Reach G (S.erase v) x y) : y ∈ B ∧ y ≠ v := by
      induction h with
      | refl => exact ⟨j,n⟩
      | @tail a b _ k l =>
        obtain ⟨r,s⟩ := mem_erase.mp k.2
        have m : b ∈ Ll := by_contra fun t => no a l.1 l.2 b (mem_sdiff.mpr ⟨s,t⟩) k.1
        exact ⟨e.closed _ l.1 l.2 _ (p.closed _ (e.subset l.1) _ m k.1) k.1,r⟩
    have g := p.sub (e.subset e.mem)
    have a := (mem_sdiff.mp i).2
    have d := crit.two_connected.2 v (low_sub g) x
      (mem_erase.mpr ⟨n,low_sub (p.sub (e.subset j))⟩) u
      (mem_erase.mpr ⟨fun k => a (k.symm ▸ g),(mem_sdiff.mp i).1⟩)
    exact a (p.sub (e.subset (stuck _ d).1))
  obtain ⟨x,j,n,y,k,a⟩ := fresh
  have h := e.subset j
  have g := silent y (mem_filter.mpr ⟨k,degIn_pos_iff.mpr ⟨_,h,a.symm⟩⟩)
  have small : B.card ≤ 2 := by
    by_contra! t
    obtain ⟨z,l,b⟩ := not_subset.mp (show ¬B ⊆ {x,v} by
      intro s
      have r := (card_le_card s).trans (card_insert_le ..)
      rw [card_singleton] at r
      omega)
    simp only [mem_insert,mem_singleton,not_or] at b
    obtain ⟨w,r,m,q⟩ := extend_block p e (test_block e.twoConn j l)
    have eq : w = contrast x z := by
      have u := q (by simp [contrast,n.symm,(Ne.symm b.2)])
      ext t
      by_cases c : t ∈ B
      · exact m _ c
      simp [u _ c,contrast,show t ≠ x by rintro rfl; contradiction,show t ≠ z by rintro rfl; contradiction]
    have zy : G.Adj z y := by
      by_contra no
      apply g.1
      exact ⟨_,eq ▸ r,by rw [test_value h (e.subset l)]; simp [a,no]⟩
    have pair : anchors G P y = {x,z} :=
      (eq_of_subset_of_card_le (insert_subset (mem_anchors.mpr ⟨h,a.symm⟩)
        (singleton_subset_iff.mpr (mem_anchors.mpr ⟨e.subset l,zy.symm⟩)))
        (by rw [card_pair (Ne.symm b.1)]; exact g.2)).symm
    obtain ⟨w',r',m',_⟩ := extend_block p e (test_block e.twoConn j e.mem)
    apply g.1
    exact ⟨_,r',by rw [anchor_weight,pair,sum_insert (by simp [(Ne.symm b.1)]),sum_singleton,
      m' x j,m' z l]; simp [contrast,n,b.1,b.2]⟩
  have eq : B = {x,v} := (eq_of_subset_of_card_le
    (insert_subset j (singleton_subset_iff.mpr e.mem)) (by rw [card_pair n]; exact small)).symm
  have lo : degIn G Ll x ≤ 1 := by
    have sub : anchors G Ll x ⊆ {v} := by
      intro y h
      obtain ⟨k,a⟩ := mem_anchors.mp h
      have t := e.closed _ j n _ (p.closed _ (e.subset j) _ k a) a
      rw [eq,mem_insert] at t
      exact t.resolve_left a.ne.symm
    exact (card_le_card sub).trans (card_singleton v).le
  have l := part (G := G) (S := S) x
  rw [(mem_filter.mp (p.sub h)).2] at l
  have pos : 0 < degIn G Ll x := by
    by_contra! z
    have edge : G.Adj x v := by
      have walk := e.twoConn.1 x j v e.mem
      have same (y) (q : Reach G B x y) : y = x := by
        induction q with
        | refl => rfl
        | tail _ a ih =>
          exact (Nat.not_lt_of_ge z (degIn_pos_iff.mpr
            ⟨_,p.sub (e.subset a.2),ih ▸ a.1⟩)).elim
      exact (n (same _ walk).symm).elim
    exact Nat.not_lt_of_ge z (degIn_pos_iff.mpr ⟨_,p.sub (e.subset e.mem),edge⟩)
  exact ⟨_,h,by omega⟩
end ThreeEdges.Boundary
