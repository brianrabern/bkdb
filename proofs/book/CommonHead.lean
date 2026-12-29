import OpenFives

/-! # Changing the common head of two arrows

When both tails are in a five, another five can replace it.
The two heads then occupy the same position in the two fives.
-/
namespace ThreeEdges.Slots
open Finset SimpleGraph BK9 BK9.V3
open scoped Classical
variable {V : Type} [DecidableEq V] {H W B A : Finset V}
  {f g : Head V} {s t : V × Bool}

structure Fork (f g : Head V) (s t : V × Bool) : Prop where
  old : f t = f s
  new : g t = g s
  head : g s ≠ f s
  first : g s ≠ s.1
  fix : ∀ u, u ≠ s → u ≠ t → g u = f u

/-- Two outgoing places can split a five only at a singleton
or the complement of a singleton. -/
theorem Five.two_out (k : Five g B)
    (out : ∀ e, e.1 ∈ A → e ≠ s → e ≠ t → g e ∈ A)
    (two : 2 ≤ (B ∩ A).card) : 4 ≤ (B ∩ A).card := by
  let D := B ∩ A
  have inc : places D ⊆ places B := fun e m => used.mpr (mem_inter.mp (used.mp m)).1
  have sub : (places D).image (link g) ⊆ insert (link g s) (insert (link g t)
      (D.powersetCard 2)) := by
    intro P m
    obtain ⟨e,h,rfl⟩ := mem_image.mp m
    by_cases i : e = s
    · rw [i];exact mem_insert_self ..
    apply mem_insert_of_mem
    by_cases j : e = t
    · rw [j];exact mem_insert_self ..
    have a := used.mp h
    obtain ⟨b,u⟩ := mem_inter.mp a
    obtain ⟨v,n⟩ := k.inside (e := e) b
    exact mem_insert_of_mem (mem_powersetCard.mpr
      ⟨insert_subset a (singleton_subset_iff.mpr (mem_inter.mpr ⟨v,out e u i j⟩)),card_pair n⟩)
  have le := (card_le_card sub).trans ((card_insert_le ..).trans
    (Nat.add_le_add_right (card_insert_le ..) _))
  rw [card_image_iff.mpr (k.full.2.mono (by exact_mod_cast inc)),slots,card_powersetCard] at le
  change 2 ≤ D.card at two
  change 4 ≤ D.card
  by_contra! small
  interval_cases D.card <;> contradiction

namespace Fork
variable (d : Fork f g s t)
include d

theorem missing (h : Five f W) (a : s.1 ∈ W) (k : Five g B)
    (b : s.1 ∈ B) : f s ∉ B := by
  intro r
  have m : link f s ∈ (places B).image (link g) := by
    rw [k.full.1]
    exact mem_powersetCard.mpr ⟨insert_subset b (singleton_subset_iff.mpr r),
      card_pair (h.inside a).2⟩
  obtain ⟨e,l,u⟩ := mem_image.mp m
  have neq : g s ∉ link f s := by simp [link,d.head,d.first]
  have i : e ≠ s := by
    rintro rfl
    exact neq (u.le (mem_insert_of_mem (mem_singleton_self _)))
  have j : e ≠ t := by
    rintro rfl
    exact neq (u.le (by simp [link,d.new]))
  have ew : e.1 ∈ W := by
    have n : e.1 ∈ link f s := u.le (mem_insert_self ..)
    rcases mem_insert.mp n with r|r
    · rwa [r]
    rw [mem_singleton.mp r];exact (h.inside a).1
  exact i (h.full.2 (used.mpr ew) (used.mpr a) (by rw [← u,link,link,d.fix e i j]))

theorem broken (h : Five f W) (a : s.1 ∈ W) : ¬ Five g W :=
  fun k => d.missing h a k a (h.inside a).1

theorem overlap (h : Five f W) (a : s.1 ∈ W) (l : t.1 ∈ W)
    (k : Five g B) (touch : (B ∩ W).Nonempty) :
    g s ∉ W ∧ B = insert (g s) (W.erase (f s)) := by
  have out (e) (m : e.1 ∈ W) (i : e ≠ s) (j : e ≠ t) : g e ∈ W := by
    rw [d.fix e i j];exact (h.inside m).1
  have esc : ¬ B ⊆ W := fun u =>
    d.broken h a ((eq_of_subset_of_card_le u (h.1.trans k.1.symm).le) ▸ k)
  have new : g s ∉ W := by
    intro m
    apply esc
    refine k.trapped (e := t) (fun e u n => ?_) touch
    by_cases i : e = s
    · rwa [i]
    exact out e u i n
  have b : s.1 ∈ B := by
    by_contra no
    apply esc
    apply k.trapped (A := B ∩ W) (e := t) _ (by simpa using touch) |>.trans inter_subset_right
    intro e m n
    obtain ⟨v,r⟩ := mem_inter.mp m
    exact mem_inter.mpr ⟨(k.inside v).1,out e r (by rintro rfl;contradiction) n⟩
  have c : t.1 ∈ B := by
    by_contra no
    apply esc
    apply k.trapped (A := B ∩ W) (e := s) _ (by simpa using touch) |>.trans inter_subset_right
    intro e m n
    obtain ⟨v,r⟩ := mem_inter.mp m
    exact mem_inter.mpr ⟨(k.inside v).1,out e r n (by rintro rfl;contradiction)⟩
  have ne : s.1 ≠ t.1 := by
    intro eq
    have u := h.full.2 (used.mpr a) (used.mpr l)
      (show link f s = link f t by simp [link,d.old,eq])
    exact esc (k.trapped (e := t) (fun e m n => out e m (u.symm ▸ n) n) touch)
  have big := k.two_out out (one_lt_card.mpr ⟨_,mem_inter.mpr ⟨b,a⟩,_,mem_inter.mpr ⟨c,l⟩,ne⟩)
  have size : (W.erase (f s)).card = 4 := by rw [card_erase_of_mem (h.inside a).1,h.1]
  have sub : B ∩ W ⊆ W.erase (f s) := by
    intro z m
    obtain ⟨i,j⟩ := mem_inter.mp m
    exact mem_erase.mpr ⟨fun e => d.missing h a k b (e ▸ i),j⟩
  have eq := eq_of_subset_of_card_le sub (size.le.trans big)
  have u : W.erase (f s) ⊆ B := eq ▸ inter_subset_left
  have v : g s ∉ W.erase (f s) := fun m => new (mem_erase.mp m).2
  exact ⟨new,(eq_of_subset_of_card_le (insert_subset (k.inside b).1 u)
    (by rw [card_insert_of_notMem v,size,k.1])).symm⟩


variable {J : V × Bool → V × Bool → V → Prop}

theorem together (h : Five f W) (a : s.1 ∈ W) (l : t.1 ∈ W)
    (k : Five g B) (touch : (B ∩ W).Nonempty) (j : J s t (g s)) :
    Region f J (W ∪ B) := by
  obtain ⟨n,eq⟩ := d.overlap h a l k touch
  have sw : s.1 ∈ B := eq.ge (mem_insert_of_mem (mem_erase.mpr ⟨(h.inside a).2,a⟩))
  have bw : g s ∈ B := (k.inside sw).1
  have z := (h.inside a).1
  have nz := d.missing h a k sw
  have other (e : V × Bool) (m : e.1 = g s) :
      f e ∈ W ∧ f e ≠ s.1 ∧ f e ≠ f s := by
    have ne : e ≠ s := fun u => n (m ▸ (u.symm ▸ a))
    have nt : e ≠ t := fun u => n (m ▸ (u.symm ▸ l))
    have v : e.1 ∈ B := m.symm ▸ bw
    obtain ⟨u,p⟩ := k.inside (e := e) v
    have diff : g e ≠ s.1 := by
      intro r
      apply ne
      exact k.full.2 (used.mpr v) (used.mpr sw) (by simp [link,m,r,pair_comm])
    rw [← d.fix e ne nt]
    have inW := mem_erase.mp ((mem_insert.mp (eq.le u)).resolve_left
      (fun q => p (m.trans q.symm)))
    exact ⟨inW.2,diff,inW.1⟩
  obtain ⟨c,i,x,y,p⟩ := h.openAt a
  let w := fun u => if u ∈ W then c u else 0
  have ca (u) (m : u ∈ W) : w u = c u := ite_eq_left m
  have out (u) (m : u ∈ W ∪ B) (o : u ∉ W) : u = g s := by
    have b := eq.le ((mem_union.mp m).resolve_left o)
    exact (mem_insert.mp b).resolve_right (fun q => o (mem_erase.mp q).2)
  refine ⟨?_,w,?_,?_⟩
  · intro e m
    by_cases v : e.1 ∈ W
    · exact mem_union_left _ (h.inside v).1
    exact mem_union_left _ (other e (out _ m v)).1
  · intro u _
    by_cases m : u ∈ W
    · rw [ca _ m]; exact i _ m
    simp [w,m]
  intro e m _ _ r
  by_cases v : e.1 ∈ W
  · rw [ca _ v,ca _ (h.inside v).1] at r
    exact ⟨s,t,g s,j,.inl (by by_contra u;exact p _ v u r),mem_union_left _ a,
      mem_union_right _ bw,mem_union_left _ z,by rw [ca _ a,x];simp [w,n],
      by rw [ca _ a,ca _ z,x,y]⟩
  obtain ⟨u,q,o⟩ := other e (out _ m v)
  have col : c (f e) = c s.1 := by rw [← ca _ u,← r,x];simp [w,v]
  exfalso
  rcases (h.2 _ u _ a q).2 with ⟨i,r⟩|⟨i,r⟩
  · exact p (f e,i) u (fun y => q (congrArg Prod.fst y)) (by rw [r];exact col)
  exact p (s.1,i) a (fun y => o (r.symm.trans (congrArg f y))) (by rw [r];exact col.symm)

theorem repair (m : W ∈ fives H f) (a : s.1 ∈ W) (sh : Shut f A) (dis : Disjoint A W)
    (best : (fives H f).card ≤ (fives H g).card) (left : J s t t.1) (right : J s t (g s)) :
    ∃ B ⊆ H, Disjoint A B ∧ Region f J (W ∪ B) := by
  have h := (in_fives.mp m).2
  have bad := d.broken h a
  have ex : ∃ B ∈ fives H g, B ∉ fives H f := by
    by_contra! inc
    have eq := eq_of_subset_of_card_le (show fives H g ⊆ fives H f from inc) best
    exact bad (in_fives.mp (eq.ge m)).2
  obtain ⟨B,v,no⟩ := ex
  obtain ⟨i,k⟩ := in_fives.mp v
  have sa := disjoint_left.mp dis.symm a
  have ta : t.1 ∉ A := fun z => disjoint_left.mp dis (sh _ z) (d.old.symm ▸ (h.inside a).1)
  have old : Shut g A := by
    intro e eA
    rw [d.fix e (by rintro rfl;contradiction) (by rintro rfl;contradiction)]
    exact sh _ eA
  have hit : s.1 ∈ B ∨ t.1 ∈ B := by
    by_contra! miss
    apply no
    exact in_fives.mpr ⟨i,unchanged k fun e b =>
      d.fix e (fun q => miss.1 (q ▸ b)) (fun q => miss.2 (q ▸ b))⟩
  refine ⟨B,i,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro x ax bx
    have u := k.trapped (e := t) (fun e q _ => old e q) ⟨x,mem_inter.mpr ⟨bx,ax⟩⟩
    exact hit.elim (fun y => sa (u y)) (fun y => ta (u y))
  by_cases l : t.1 ∈ W
  · have touch : (B ∩ W).Nonempty := hit.elim (fun y => ⟨_,mem_inter.mpr ⟨y,a⟩⟩)
      (fun y => ⟨_,mem_inter.mpr ⟨y,l⟩⟩)
    exact d.together h a l k touch right
  have sep : Disjoint B W := by
    apply Finset.disjoint_left.mpr
    intro x bx wx
    have out : Narrow g W s := by
      intro e u q
      rw [d.fix e q (by rintro rfl;contradiction)]
      exact (h.inside u).1
    have inc := k.trapped out ⟨x,mem_inter.mpr ⟨bx,wx⟩⟩
    exact bad ((eq_of_subset_of_card_le inc (h.1.trans k.1.symm).le) ▸ k)
  exact split_region h a (by rw [d.old];exact (h.inside a).1) d.fix left k
    (hit.resolve_left (fun u => disjoint_left.mp sep u a)) sep
end Fork
end ThreeEdges.Slots
