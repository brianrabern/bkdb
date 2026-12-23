import DirectInitial

/-! # XIV §4. Restoring a moving tip and any row reserved on its triangle. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B R H : Finset V} {q y p z : V} {f : Frame G A q y} {g : Frame G B p z}
    {a : f.Basic} {b : g.Basic} {c h : V → ℕ}

omit [Fintype V] [DecidableRel G.Adj] in
theorem Spoiled.next (s : Spoiled f R c) (sub : R ⊆ H) (keep : ∀ x ∈ R, h x = c x) :
    Spoiled f H h := fun _ k => s _ (fun x i => (k _ (sub i)).trans (keep x i))

omit [DecidableRel G.Adj] in
theorem Initial.next (s : Initial f a R c) (sub : R ⊆ H) (keep : ∀ x ∈ R, h x = c x)
    (small : H ⊆ R ∪ g.block) (dis : Disjoint f.block g.block) : Initial f a H h := by
  refine ⟨small.trans (union_subset s.1 ?_),s.2.1.trans sub,?_⟩
  · exact fun _ i => mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp dis i⟩)
  rw [keep _ (s.2.1 a.smem),keep _ (s.2.1 a.vmem),s.2.2]

omit [Fintype V] [DecidableRel G.Adj] in
theorem Pending.next (s : Pending f g R c) (sub : R ⊆ H) (keep : ∀ x ∈ R, h x = c x)
    (small : H ⊆ R ∪ f.block) (dis : Disjoint f.block g.block) : Pending f g H h := by
  rcases s with s|⟨e,x,i,k,l⟩
  · exact .inl (s.next sub keep)
  exact .inr ⟨e.trans sub,x,i,k,fun j =>
    disjoint_right.mp dis (g.tri i) ((mem_union.mp (small j)).resolve_left l)⟩

def Primed (f : Frame G A q y) (R : Finset V) (c : V → ℕ) :=
  Disjoint f.T R ∧ y ∈ R ∧ ∃ a : f.Basic, a.pair ⊆ R ∧ c a.s = c a.v

omit [Fintype V] [DecidableRel G.Adj] in
theorem Primed.next (s : Primed f R c) (sub : R ⊆ H) (keep : ∀ x ∈ R, h x = c x)
    (small : H ⊆ R ∪ g.block) (dis : Disjoint f.block g.block) : Primed f H h := by
  obtain ⟨l,i,a,k,e⟩ := s
  exact ⟨(disjoint_union_right.mpr ⟨l,dis.mono_left f.middle⟩).mono_right small,
    sub i,a,k.trans sub,by rw [keep _ (k a.smem),keep _ (k a.vmem),e]⟩

theorem Primed.finish (r : Primed f R c) (m : Minimum G) (hc : Good G c R)
    (win : Spoiled f R c ∨ ∃ x ∈ f.E q, x ∉ R) : Extends G c R f.block := by
  obtain ⟨dis,yi,a,k,e⟩ := r
  rw [f.split,Extends,union_insert,insert_eq_of_mem (mem_union_left _ yi)]
  rcases win with s|⟨x,i,j⟩
  · exact f.finish m hc dis a.hs a.hv (k a.smem) (k a.vmem) e
      (fun _ old force => s _ old (force.equal _ f.tip _ f.other))
  exact f.finish_blank m hc dis a.hs a.hv (k a.smem) (k a.vmem) e i j

theorem reserve (m : Minimum G) (hc : Good G c R) (dis : Disjoint f.block g.block)
    (dj : Disjoint f.T R) (dk : Disjoint g.T R)
    (E : f.E q ⊆ R) {x t : V} (i : x ∈ B) (j : t ∈ B) (n : x ≠ t)
    (k : x ∈ f.E f.w) (l : x ∉ R) (to' : t ∉ R) :
    ∃ h, (∀ v ∈ R, h v = c v) ∧ Good G h (insert x R) ∧ Spoiled f (insert x R) h := by
  have fo := f.middle f.other
  have wo := disjoint_left.mp dis fo
  have ts := g.tri j
  have tw : f.w ≠ t := fun e => wo (e.symm ▸ ts)
  have wt : f.w ∉ g.T := fun e => wo (g.middle e)
  have tt : t ∉ g.T := disjoint_right.mp g.apart (mem_union_left _ j)
  let Z := insert f.w (insert t g.T)
  have le := deleted_neighbors m (G := G) (S := R) (z := x) (A := Z)
    (fun _ h => mem_sdiff.mpr ⟨mem_univ _,fun a => by
      rcases mem_insert.mp a with e|a
      · exact disjoint_left.mp dj f.other (e ▸ h)
      rcases mem_insert.mp a with e|a
      · exact to' (e ▸ h)
      exact disjoint_left.mp dk a h⟩)
    (by
      intro u h
      rcases mem_insert.mp h with rfl|h
      · exact (f.ext _ f.other _ k).1.symm
      rcases mem_insert.mp h with rfl|h
      · exact g.triangle.isClique i j n
      exact (g.centre.full _ h _ (mem_union_left _ i)).symm)
  unfold Z at le
  rw [card_insert_of_notMem (by simp [tw,wt]),card_insert_of_notMem tt] at le
  obtain ⟨v,vi,vo⟩ := exists_mem_notMem_of_card_lt_card
    (show (seen G c R x ∪ (f.E q).image c).card < (range 8).card by
      have := (card_union_le ..).trans (Nat.add_le_add (card_seen_le (G := G) c R x)
        (card_image_le (f := c) (s := f.E q)))
      rw [f.pair _ f.tip] at this
      rw [card_range]; have := g.centre.size; omega)
  rw [mem_union,not_or] at vo
  have keep (u) (h : u ∈ R) : Function.update c x v u = c u :=
    Function.update_of_ne (show u ≠ x from fun e => l (e ▸ h)) ..
  refine ⟨_,keep,extend_one hc l (mem_range.mp vi) vo.1,?_⟩
  intro h old eq
  have hit := mem_image_of_mem h k
  rw [← eq] at hit
  obtain ⟨u,mu,e⟩ := mem_image.mp hit
  rw [old _ (mem_insert_of_mem (E mu)),keep _ (E mu),old _ (mem_insert_self ..),
    Function.update_self] at e
  exact vo.2 (mem_image.mpr ⟨u,mu,e⟩)

theorem advance (m : Minimum G) (hc : Good G c R) (dis : Disjoint f.block g.block)
    (dj : Disjoint f.T R) (r : Initial g b R c) (k : Prop) (need : k → Pending f g R c) :
    ∃ H : Finset V, ∃ h, R ⊆ H ∧ H ⊆ R ∪ g.block ∧ (∀ x ∈ R, h x = c x) ∧
      Good G h H ∧ Primed g H h ∧ (k → Spoiled f H h) := by
  classical
  have off (x) (i : x ∈ B) (n : x ≠ b.s) : x ∉ R :=
    fun j => (g.keep b.hs b.hv).2 x i n (r.1 j)
  obtain ⟨d,old,good⟩ := g.restore_y m hc b.hs off
  have after : Primed g (insert z R) d :=
    ⟨disjoint_insert_right.mpr ⟨g.yT,(g.keep b.hs b.hv).1.mono_right r.1⟩,mem_insert_self ..,
      b,r.2.1.trans (subset_insert ..),by rw [old _ (r.2.1 b.smem),old _ (r.2.1 b.vmem),r.2.2]⟩
  have small : insert z R ⊆ R ∪ g.block :=
    insert_subset (mem_union_right _ g.tip_y) subset_union_left
  by_cases win : k → Spoiled f R c
  · exact ⟨_,d,subset_insert ..,small,old,good,after,fun l => (win l).next (subset_insert ..) old⟩
  push Not at win
  obtain ⟨on,fail⟩ := win
  obtain ⟨e,x,i,j,l⟩ := (need on).resolve_left fail
  obtain ⟨t,ti,tx,ts⟩ := spare g.triangle.card_eq x b.s
  have away (u) (ui : u ∈ B) (h : u ∉ R) : u ∉ insert z R :=
    fun p => g.yA ((mem_insert.mp p).resolve_right h ▸ ui)
  have dj' := disjoint_insert_right.mpr
    ⟨fun h => disjoint_left.mp dis (f.middle h) g.tip_y,dj⟩
  obtain ⟨h,stay,ok,spoiled⟩ := reserve m good dis dj' after.1 (e.trans (subset_insert ..))
    i ti tx.symm j (away x i l) (away t ti (off _ ti ts))
  obtain ⟨dk,zr,u,up,eq⟩ := after
  exact ⟨_,h,(subset_insert ..).trans (subset_insert ..),
    insert_subset (mem_union_right _ (g.tri i)) small,
    fun _ p => (stay _ (mem_insert_of_mem p)).trans (old _ p),ok,
    ⟨disjoint_insert_right.mpr ⟨disjoint_right.mp g.apart (mem_union_left _ i),dk⟩,
      mem_insert_of_mem zr,u,up.trans (subset_insert ..),
      by rw [stay _ (up u.smem),stay _ (up u.vmem),eq]⟩,fun _ => spoiled⟩

end BK9.V3.Direct
