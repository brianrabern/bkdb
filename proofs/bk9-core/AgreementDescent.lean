import AgreementPalette

/-! The last neighbors would have to carry the agreement on a smaller shore. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R T : Finset V} {F : Finset (Finset V)} {x y v w : V}

namespace Bundle
variable (p : Bundle G R T F x y)
include p

omit [Fintype V] in
theorem thin {u} (m : u ∈ T) : degIn G R u ≤ 4 := by
  obtain ⟨D,k,l⟩ := p.cover u m
  exact (p.piece D k).low u l

omit [Fintype V] in
theorem outside {u} (m : u ∈ R) (e : G.Adj x u) (o : u ∉ T) :
    u ∈ anchors G (Common.off R T x y) x :=
  mem_anchors.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨m,o⟩,by
    simp [e.ne.symm,show u ≠ y from fun a => p.miss (a ▸ e)]⟩,e⟩

omit [Fintype V] in
theorem lastLE (many : 3 ≤ F.card) (dx : degIn G R x ≤ 4) :
    degIn G (Common.off R T x y) x ≤ 1 := by
  have k := degIn_union (G := G) (disjoint_sdiff (s := T) (t := R)) x
  rw [union_sdiff_of_subset p.sub,p.degree x p.first] at k
  exact (degIn_mono (G := G) (show Common.off R T x y ⊆ R \ T from sdiff_subset) x).trans
    (by omega)

variable (h : Least G S) (sub : R ⊂ S) (hx : HighAt G S x) (hy : HighAt G S y)
  (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4)
  (low : T ⊆ lowPart G 4 S) (many : 3 ≤ F.card)
include h hx

omit [Fintype V] in
theorem noFour (low' : T ⊆ lowPart G 4 S) (size : 3 ≤ F.card)
    (hv : HighAt G S v) (e : G.Adj x v) : ¬ DoubleAt G S w v := by
  rintro ⟨Q,hi,sz,cl,m,_⟩
  have xm : x ∈ Q := by
    by_contra out
    obtain ⟨j,n,d⟩ := exists_mem_ne (show 1 < Q.card by omega) v
    have a := h.frame.cluster hx (hi j n) hv (fun l => out (l.symm ▸ n)) e (cl _ n _ m d)
    exact d (h.frame.single hi sz cl x hx.1 out _ n _ m a e)
  have inc : Q.erase x ⊆ anchors G S x := by
    intro j n
    obtain ⟨d,l⟩ := mem_erase.mp n
    exact mem_anchors.mpr ⟨(hi j l).1,cl _ xm _ l d.symm⟩
  have dis : Disjoint T (Q.erase x) := by
    apply Finset.disjoint_left.mpr
    intro i a b
    have := (mem_filter.mp (low' a)).2
    have := (hi i (mem_erase.mp b).2).2
    omega
  have cap := reserve (low'.trans (filter_subset ..)) inc dis
  rw [card_erase_of_mem xm,sz,hx.2,p.degree x p.first] at cap
  omega

include dx many
omit [Fintype V] in
theorem alone (m : v ∈ anchors G (Common.off R T x y) x) (hv : HighAt G S v)
    (hw : HighAt G S w) (wm : w ∈ Common.off R T x y) (e : G.Adj v w) : False := by
  have n : x ≠ w := fun a => (mem_sdiff.mp wm).2 (by simp [a])
  have xw := h.frame.cluster hx hw hv n (mem_anchors.mp m).2 e.symm
  exact e.ne (card_le_one.mp (p.lastLE many dx) v m w (mem_anchors.mpr ⟨wm,xw⟩))

include sub hy dy low
theorem descend (a : ForcedPair G R x y) (hv : HighAt G S v)
    (m : v ∈ anchors G (Common.off R T x y) x) : False := by
  let W := Common.off R T x y
  have sw : W ⊂ S := Finset.ssubset_of_subset_of_ssubset
    (sdiff_subset.trans sdiff_subset) sub
  have rev : Common.off R T y x = W := by simp only [W,Common.off,Finset.pair_comm y x]
  have le : degIn G W y ≤ 1 := rev ▸ p.rev.lastLE many dy
  have eq (c : V → ℕ) (hc : FourOn G W c) :=
    p.trace dx dy (by omega) a hc
  obtain ⟨c,b,g⟩ := h.crit.colour_proper sw
  have hit : c v ∈ (anchors G W y).image c :=
    (eq c ⟨b,g⟩) ▸ mem_image_of_mem c m
  obtain ⟨w,n,_⟩ := mem_image.mp hit
  obtain ⟨vm,xv⟩ := mem_anchors.mp m
  obtain ⟨wm,yw⟩ := mem_anchors.mp n
  have ne : v ≠ w := fun d => p.miss (h.frame.cluster hx hy hv p.sep xv (d.symm ▸ yw))
  have smaller : ForcedPair G W w v := by
    refine ⟨wm,vm,ne.symm,fun f hf => ?_⟩
    have z : f v ∈ (anchors G W y).image f := (eq f hf) ▸ mem_image_of_mem f m
    obtain ⟨u,k,t⟩ := mem_image.mp z
    rwa [card_le_one.mp le u k w n] at t
  have drop {i j} (e : G.Adj i j) (s : i ∈ S) (o : i ∉ W) :
      degIn G W j < degIn G S j := by
    have k := reserve sw.1 (singleton_subset_iff.mpr (mem_anchors.mpr ⟨s,e.symm⟩))
      (by simp [o])
    rw [card_singleton] at k
    exact k
  have dv := drop xv hx.1 (by simp [W,Common.off])
  have dw := drop yw hy.1 (by simp [W,Common.off])
  have cap := h.frame.cap w (sw.1 wm)
  have floor := h.crit.min_degree (sw.1 wm)
  have lv : degIn G W v ≤ 4 := by have := hv.2; omega
  by_cases k : degIn G S w = 4
  · exact p.noFour h hx low many hv xv (h.mixed sw (mem_filter.mpr ⟨sw.1 wm,k⟩) hv
      (by omega) lv smaller)
  have hw : HighAt G S w := ⟨sw.1 wm,by omega⟩
  classical
  obtain ⟨X,H,u⟩ := h.witness sw hw hv (by omega) lv smaller
  obtain ⟨i,l,r⟩ := u.neighbor
  have s := u.xr l.1
  rcases r with r|r
  · exact p.rev.alone h hy dy many (by rw [rev]; exact n) hw (u.high l) (by rw [rev]; exact s) r
  exact p.alone h hx dx many m hv (u.high l) s r

/- Three mutually separated connected pieces with one contact at
each end cannot occur between any two exposed agreeing highs. -/
omit many in
theorem atMostTwo (a : ForcedPair G R x y) : F.card ≤ 2 := by
  by_contra! k
  classical
  obtain ⟨X,H,u⟩ := h.witness sub hx hy dx dy a
  obtain ⟨v,l,r⟩ := u.neighbor
  have o : v ∉ T := by
    intro m
    have := (mem_filter.mp (low m)).2
    have := (u.high l).2
    omega
  rcases r with e|e
  · exact p.descend h sub hx hy dx dy low k a (u.high l) (p.outside (u.xr l.1) e o)
  exact p.rev.descend h sub hy hx dy dx low k
    ⟨a.2.1,a.1,a.2.2.1.symm,fun c b => (a.2.2.2 c b).symm⟩ (u.high l)
    (p.rev.outside (u.xr l.1) e o)

end Bundle
end BK9.V3.Agreement
