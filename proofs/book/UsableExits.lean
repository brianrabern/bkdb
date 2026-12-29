import BlankExits

/-! # Each spare needs two exits that agree at just one end -/
namespace ThreeEdges
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation Palette
namespace Palette
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : V} {A B : Finset V} {c d : V → ℕ}

/-- Two ordered pairs with just one coordinate in common. -/
def Fork (E : Finset (ℕ × ℕ)) :=
  (∃ i j k, j ≠ k ∧ (i,j) ∈ E ∧ (i,k) ∈ E) ∨
  (∃ i j k, j ≠ k ∧ (j,i) ∈ E ∧ (k,i) ∈ E)

theorem Fork.mono {E H : Finset (ℕ × ℕ)} (f : Fork E) (sub : E ⊆ H) : Fork H := by
  rcases f with ⟨i,j,k,n,a,b⟩ | ⟨i,j,k,n,a,b⟩
  · exact .inl ⟨i,j,k,n,sub a,sub b⟩
  exact .inr ⟨i,j,k,n,sub a,sub b⟩

private theorem no_fork {E : Finset (ℕ × ℕ)} (no : ¬ Fork E) : Room 3 E := by
  intro I J ni nj sub
  obtain ⟨i,a⟩ := ni
  obtain ⟨j,b⟩ := nj
  have l : I.card ≤ 1 := card_le_one.mpr fun u h v k => by_contra fun n =>
    no (.inr ⟨j,u,v,n,sub (mem_product.mpr ⟨h,b⟩),sub (mem_product.mpr ⟨k,b⟩)⟩)
  have r : J.card ≤ 1 := card_le_one.mpr fun u h v k => by_contra fun n =>
    no (.inl ⟨i,u,v,n,sub (mem_product.mpr ⟨a,h⟩),sub (mem_product.mpr ⟨a,k⟩)⟩)
  omega

/-- The inside colouring extends, but the exterior can be repainted
arbitrarily. Only components reached directly from x need be tested. -/
theorem fork (bad : ¬ ColOn G (insert x (A ∪ B)) 4)
    (out : x ∉ A ∪ B) (dis : Disjoint A B) (pc : Paint G (A ∪ B) 4 c)
    (pd : Paint G B 4 d) (old : degIn G A x ≤ 3) (new : degIn G B x ≤ 3)
    (cap : degIn G A x + degIn G B x ≤ 5) :
    ∃ C, Component G B C ∧ 0 < degIn G C x ∧ Fork (types G C A d c) := by
  classical
  by_contra! no
  have small (C) (k : Component G B C) (meet : 0 < degIn G C x) :=
    no_fork (no C k meet)
  have sub : A ⊆ A ∪ B := subset_union_left
  have left : Paint G A 4 c :=
    ⟨fun _ h => pc.1 _ (sub h),fun _ h _ i => pc.2 _ (sub h) _ (sub i)⟩
  obtain ⟨C,k,_,rect,size,full⟩ := concentrate bad out dis left pd old new cap
    (fun C k hit I J a b e => Nat.lt_succ_of_lt (small C k (hit pc) I J a b e))
  have a : 4 ≤ (available G A 4 x c).card + degIn G A x := slots
  have b : 4 ≤ (available G C 4 x d).card + degIn G C x := slots
  have := degIn_mono (G := G) k.sub x
  have := small C k (by omega) _ _ (card_pos.mp (by omega)) (card_pos.mp (by omega)) rect
  omega
end Palette

namespace Support.Policy
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {K : Holds V} {Y W A B : Finset V} {w : V} {c d : V → ℕ}

/-- Every spare needs a connected piece touching it, even after all
fixed components private to its rivals have been deleted simultaneously. -/
theorem Offer.usable (o : P.Offer G r K s b w W)
    (m : Reverse.Minimum G) (sel : P.Selected G r K) (p : P.BestPaint G r K s b Y)
    (blank : o.high ∈ s b \ Y) (old : A = W.erase o.high)
    (cov : Y = A ∪ B) (dis : Disjoint A B)
    (pc : Paint G Y 4 c) (pd : Paint G B 4 d) :
    ∃ D ⊆ B, ConnOn G D ∧ 0 < degIn G D w ∧
      Fork (types G D (A \ fixed G s b) d c) ∧
      ∀ q ∈ o.pool, q ≠ w → ∀ Z ⊆ fixed G s b, ConnOn G Z →
        ∀ z ∈ Z, z ∉ W → G.Adj q z → Disjoint Z D := by
  classical
  subst A
  obtain ⟨dep,next⟩ := o.move_data m sel
  let t := exchange s b o.high w
  have step : P.Move G r K b s t := ⟨o.graph,_,W,o.high,w,dep,rfl,next⟩
  have part : insert w Y ⊆ t b := by
    simp only [t,exchange,↓reduceIte]
    exact insert_subset_insert _ (fun v h =>
      mem_erase.mpr ⟨fun e => (mem_sdiff.mp blank).2 (e ▸ h),p.sub h⟩)
  obtain ⟨T,sub,F,dec,crit,supp⟩ := exists_criticalOn (p.swap blank o.away step)
  have f : Witness G (t b) F T := ⟨sub.trans part,dec,crit⟩
  let A := W.erase o.high
  have inc : A ∪ (B ∩ T) ⊆ Y := by
    rw [cov]; exact union_subset subset_union_left (inter_subset_left.trans subset_union_right)
  have bad : ¬ ColOn F (insert w (A ∪ (B ∩ T))) 4 := by
    apply mt _ crit.bad
    intro paint
    refine colOn_of_subgraph paint ?_ (fun _ _ _ _ e => e)
    intro i h
    rcases mem_insert.mp (sub h) with eq|k
    · exact mem_insert.mpr (.inl eq)
    rcases mem_union.mp (cov.le k) with a|b'
    · exact mem_insert_of_mem (mem_union_left _ a)
    exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨b',h⟩))
  have out : w ∉ A ∪ (B ∩ T) := fun h => o.away (p.sub (inc h))
  have l : Paint F (A ∪ (B ∩ T)) 4 c :=
    ⟨fun i h => pc.1 i (inc h),fun i h j k e => pc.2 i (inc h) j (inc k) (dec e)⟩
  have r' : Paint F (B ∩ T) 4 d :=
    ⟨fun i h => pd.1 i (mem_inter.mp h).1,fun i h j k e =>
      pd.2 i (mem_inter.mp h).1 j (mem_inter.mp k).1 (dec e)⟩
  have cap := degIn_mono (G := G) ((subset_insert ..).trans part) w
  have rw := (dep.enters m next).1
  have five : degIn G (t b) w = 5 := ((next.1.1.1 b).1.opposite (m.degree_le _) rw.1 rw.2).1
  rw [cov,degIn_union dis,five] at cap
  have lo := o.two_stay m sel dep
  have hi := o.three_old m sel p.sink dep next
  have bound {U R : Finset V} (h : U ⊆ R) : degIn F U w ≤ degIn G R w := by
    apply card_le_card
    exact fun _ k => mem_anchors.mpr ⟨h (mem_anchors.mp k).1,dec (mem_anchors.mp k).2⟩
  have a := bound (Subset.refl (W.erase o.high))
  have b' := bound (show B ∩ T ⊆ B from inter_subset_left)
  unfold A at *
  obtain ⟨C,k,meet,pair⟩ := Palette.fork bad out (dis.mono_right inter_subset_left)
    l r' (by omega) (by omega) (by omega)
  obtain ⟨D,g,cd⟩ := larger_component dec k
  have dt := g.sub.trans inter_subset_right
  refine ⟨D,g.sub.trans inter_subset_left,g.conn,meet.trans_le (bound cd),pair.mono ?_,?_⟩
  · apply image_mono
    intro e h
    obtain ⟨vc,ua,vu⟩ := mem_cutEdges.mp h
    obtain ⟨vt,ut⟩ := supp vu
    have port := (dep.cut_sub m sel p.sink next .refl next f).1
      (show (e.2,e.1) ∈ cutEdges G (W.erase o.high ∩ T) ((T \ W.erase o.high).erase w) from
        mem_cutEdges.mpr ⟨mem_inter.mpr ⟨ua,ut⟩,mem_erase.mpr
        ⟨fun eq => out (mem_union_right _ (eq ▸ g.sub (cd vc))),
          mem_sdiff.mpr ⟨vt,disjoint_right.mp dis (mem_inter.mp (g.sub (cd vc))).1⟩⟩,
          (dec vu).symm⟩)
    exact mem_cutEdges.mpr ⟨cd vc,
      mem_sdiff.mpr ⟨ua,(mem_sdiff.mp (mem_cutEdges.mp port).1).2⟩,dec vu⟩
  intro q hq ne Z fix conn z hz miss e
  let rival : P.Offer G r K s b q W := {o with spare := hq}
  have off : q ∉ t b := by simp [t,exchange,ne,rival.away]
  exact (rival.absent m sel p.sink fix conn hz miss e (.single step) off f).mono_right dt

#print axioms Offer.usable
end Support.Policy
end ThreeEdges
