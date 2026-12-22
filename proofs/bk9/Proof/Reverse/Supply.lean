import Reverse.Six
/-! Removable vertices and tight components used in §§1, 7 and 8. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J Q : Finset V} {x y z : V} {k : ℕ}

theorem unique_swap {c : V → ℕ} (hc : ∀ a ∈ J.erase y, c a < k)
    (ha : ∀ a ∈ J.erase y, ∀ b ∈ J.erase y, G.Adj a b → c a ≠ c b)
    (hx : x ∈ anchors G J y)
    (hu : ∀ b ∈ anchors G J y, c b = c x → b = x) : x ∈ removable G J k := by
  have he := mem_erase_of_mem_anchors hx
  refine mem_removable.mpr ⟨(mem_erase.mp he).2, ?_⟩
  let f := Function.update c y (c x)
  have eq : ∀ a ∈ J.erase x, G.Adj y a → f y ≠ f a := by
    intro a h e
    simp only [f,Function.update_self,Function.update_of_ne e.ne']
    exact fun hh => (mem_erase.mp h).1 (hu _ (mem_anchors.mpr ⟨(mem_erase.mp h).2,e⟩) hh.symm)
  refine ⟨f,?_,?_⟩
  · intro a h
    by_cases a' : a = y
    · subst a; simpa [f] using hc _ he
    · simpa [f,a'] using hc a (mem_erase.mpr ⟨a',(mem_erase.mp h).2⟩)
  · intro a h b g e
    by_cases a' : a = y
    · subst a; exact eq b g e
    by_cases b' : b = y
    · subst b; exact (eq a h e.symm).symm
    simpa [f,a',b'] using ha a (mem_erase.mpr ⟨a',(mem_erase.mp h).2⟩)
      b (mem_erase.mpr ⟨b',(mem_erase.mp g).2⟩) e

theorem low_propagates (hn : ¬ ColOn G J k) (hy : y ∈ removable G J k)
    (hd : degIn G J y ≤ k) (hx : x ∈ J) (e : G.Adj y x) : x ∈ removable G J k :=
  mem_removable.mpr ⟨hx,colOn_erase_of_adj hn (mem_removable.mp hy).2 hd hx e⟩

/-- An erasure with one extra neighbour leaves at most two neighbours
that cannot be erased. If there are two, they are nonadjacent. -/
theorem missed_pair (hn : ¬ ColOn G J k) (hy : y ∈ removable G J k)
    (hd : degIn G J y ≤ k+1) (hx : x ∈ anchors G J y \ removable G J k)
    (hz : z ∈ anchors G J y \ removable G J k) (hne : x ≠ z) :
    ¬ G.Adj x z ∧ ∀ b ∈ anchors G J y \ removable G J k, b = x ∨ b = z := by
  have eq : degIn G J y = k+1 := by
    by_contra ne
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    exact b (low_propagates hn hy (by omega) (mem_anchors.mp a).1 (mem_anchors.mp a).2)
  obtain ⟨c,hc,ha⟩ := (mem_removable.mp hy).2
  have dup : ∀ b ∈ anchors G J y \ removable G J k,
      ∃ w ∈ anchors G J y, w ≠ b ∧ c w = c b := by
    intro b hb
    obtain ⟨a,g⟩ := mem_sdiff.mp hb
    by_contra! h
    exact g (unique_swap hc ha a fun w hw e => Classical.byContradiction fun ne => h _ hw ne e)
  have a := (mem_sdiff.mp hx).1
  have b := (mem_sdiff.mp hz).1
  obtain ⟨e,h⟩ := repeat_unique eq (image_anchors_eq_range hn hc ha) a b hne (dup x hx) (dup z hz)
  exact ⟨fun ad => ha _ (mem_erase_of_mem_anchors a) _ (mem_erase_of_mem_anchors b) ad e,
    fun w h' => h w (mem_sdiff.mp h').1 (dup w h')⟩

theorem rem_neighbors (hn : ¬ ColOn G J k) (hy : y ∈ removable G J k)
    (hd : degIn G J y = k+1) : k-1 ≤ degIn G (removable G J k) y := by
  let B := anchors G J y \ removable G J k
  have bound : B.card ≤ 2 := by
    by_contra! hlt
    obtain ⟨a,ha,b,hb,d,hd',_,h1,h2⟩ := two_lt_card.mp hlt
    exact ((missed_pair hn hy hd.le ha hb (by grind)).2 d hd').elim h1.symm h2.symm
  have e : anchors G J y ∩ removable G J k = anchors G (removable G J k) y := by
    ext; simp only [mem_inter,mem_anchors,mem_removable]; tauto
  have h := card_sdiff_add_card_inter (anchors G J y) (removable G J k)
  rw [e] at h
  unfold B at bound
  unfold degIn at *
  omega

theorem six_removable (hn : ¬ ColOn G J 5) (hy : y ∈ removable G J 5)
    (hd : degIn G J y ≤ 6) (hs : Q ⊆ J) (hq : G.IsNClique 6 Q) :
    (Q \ removable G J 5).card ≤ 1 := by
  have hyq : y ∈ Q := by
    by_contra h
    have hm : Q ⊆ J.erase y := by
      intro z hz; exact mem_erase.mpr ⟨by grind,hs hz⟩
    obtain ⟨c,hc,ha⟩ := (mem_removable.mp hy).2
    have a : Set.MapsTo c Q (range 5) := fun v hv => mem_range.mpr (hc v (hm hv))
    have b : Set.InjOn c Q := by
      intro v hv w hw eq
      by_contra ne
      exact ha v (hm hv) w (hm hw) (hq.isClique hv hw ne) eq
    have hc' := card_le_card_of_injOn c a b
    rw [hq.card_eq,card_range] at hc'
    omega
  have a : Q \ removable G J 5 ⊆ anchors G J y \ removable G J 5 := by
    intro w hw
    obtain ⟨b,c⟩ := mem_sdiff.mp hw
    exact mem_sdiff.mpr ⟨mem_anchors.mpr ⟨hs b,hq.isClique hyq b (by grind)⟩,c⟩
  apply card_le_one.mpr
  intro v hv w hw
  by_contra ne
  exact (missed_pair hn hy hd (a hv) (a hw) ne).1
    (hq.isClique (mem_sdiff.mp hv).1 (mem_sdiff.mp hw).1 ne)

theorem UniqueSix.nonremovable_bounds {r : V} {X : Finset (Finset V)} (h : UniqueSix G J Q) (m : Marks G (J \ Q) X)
    (hn : ¬ ColOn G J 5) (hy : y ∈ removable G J 5)
    (hs : r ∈ Q) (hr : r ∉ removable G J 5) :
    5 ≤ links G Q (keep (J \ Q) X) ∧ 5 ≤ (Q ∩ removable G J 5).card := by
  have a := six_removable hn hy (h.delta _ (mem_removable.mp hy).1) h.sub h.six
  have b := card_sdiff_add_card_inter Q (removable G J 5)
  have := h.six.card_eq
  exact ⟨h.five_links m hs hr,by omega⟩
end BK9.Reverse
