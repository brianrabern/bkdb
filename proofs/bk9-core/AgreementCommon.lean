import AgreementBoundary

/-! Equal colors on two nonadjacent vertices buy one unit of list slack
throughout their common neighborhood. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R T : Finset V} {x y : V} {c : V → ℕ}

structure Common (G : SimpleGraph V) (S T : Finset V) (x y : V) : Prop where
  sub : T ⊆ S
  size : T.card = 3
  sx : x ∈ S
  sy : y ∈ S
  ne : x ≠ y
  miss : ¬ G.Adj x y
  l : ∀ i ∈ T, G.Adj x i
  r : ∀ i ∈ T, G.Adj y i

namespace Common
variable (p : Common G S T x y)
include p

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem out : x ∉ T ∧ y ∉ T :=
  ⟨fun m => (p.l x m).ne rfl,fun m => (p.r y m).ne rfl⟩

abbrev off (S T : Finset V) (x y : V) := (S \ T) \ {x,y}

omit [DecidableRel G.Adj] in
theorem away : off S T x y ⊂ S := by
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < T.card by rw [p.size]; decide)
  exact ⟨sdiff_subset.trans sdiff_subset,
    fun h => (mem_sdiff.mp (mem_sdiff.mp (h (p.sub m))).1).2 m⟩

theorem extend (few : degIn G S x + degIn G S y ≤ 9)
    (hc : FourOn G (off S T x y) c) :
    ∃ d, FourOn G (S \ T) d ∧ d x = d y ∧ ∀ i ∈ off S T x y, d i = c i := by
  have ds : Disjoint (off S T x y) T := disjoint_sdiff.symm.mono_left sdiff_subset
  have a := reserve p.away.1 (show T ⊆ anchors G S x from
    fun i m => mem_anchors.mpr ⟨p.sub m,p.l i m⟩) ds
  have b := reserve p.away.1 (show T ⊆ anchors G S y from
    fun i m => mem_anchors.mpr ⟨p.sub m,p.r i m⟩) ds
  have k : #(({x,y} : Finset V).biUnion (anchors G (off S T x y))) ≤ 3 := by
    rw [biUnion_insert,singleton_biUnion]
    apply (card_union_le ..).trans
    change degIn G (off S T x y) x + degIn G (off S T x y) y ≤ 3
    have := p.size
    omega
  obtain ⟨d,h,keep,eq⟩ := put hc (by simp [p.miss,show ¬ G.Adj y x from fun e => p.miss e.symm]) k
  exact ⟨d,h,eq x (by simp) y (by simp),fun i m => keep i (mem_sdiff.mp m).2⟩

omit p in
theorem blocked (h : CriticalOn G S) (hc : FourOn G (S \ T) c) :
    ¬ ListCol G T (residual G S T c) := by
  intro col
  obtain ⟨d,b,k⟩ := glue (fun i m => mem_range.mpr (hc.bound i m)) hc.valid col
  exact h.bad ⟨d,fun i m => mem_range.mp (b i m),k⟩

theorem repeatBound (eq : c x = c y) {i} (m : i ∈ T) :
    5 + degIn G T i ≤ #(residual G S T c i) + degIn G S i := by
  have a : x ∈ anchors G (S \ T) i :=
    mem_anchors.mpr ⟨mem_sdiff.mpr ⟨p.sx,p.out.1⟩,(p.l i m).symm⟩
  have b : y ∈ anchors G (S \ T) i :=
    mem_anchors.mpr ⟨mem_sdiff.mpr ⟨p.sy,p.out.2⟩,(p.r i m).symm⟩
  have k : #((anchors G (S \ T) i).image c) < degIn G (S \ T) i :=
    lt_of_le_of_ne card_image_le fun e => p.ne ((card_image_iff.mp e) a b eq)
  have l : #(range 4) - #((anchors G (S \ T) i).image c) ≤ #(residual G S T c i) :=
    le_card_sdiff ..
  have s := degIn_union (G := G) (disjoint_sdiff (s := T) (t := S)) i
  rw [union_sdiff_of_subset p.sub] at s
  rw [card_range] at l
  omega

theorem tight (h : CriticalOn G S) (f : Frame G S) (conn : ConnOn G T)
    (hc : FourOn G (S \ T) c) (eq : c x = c y) (i) (m : i ∈ T) :
    HighAt G S i ∧ degIn G T i = #(residual G S T c i) := by
  have bound (j) (n : j ∈ T) : degIn G T j ≤ #(residual G S T c j) := by
    have := p.repeatBound eq n
    have := f.cap j (p.sub n)
    omega
  have exactSize := (bound i m).eq_or_lt.resolve_right fun lt =>
    blocked h hc (listCol_of_reach_surplus T _ bound
      fun j n => ⟨i,m,lt,conn j n i m⟩)
  have := p.repeatBound eq m
  have := f.cap i (p.sub m)
  exact ⟨⟨p.sub m,by omega⟩,exactSize⟩

theorem shape (h : Least G S) (conn : ConnOn G T)
    (twoHigh : HighAt G S x → HighAt G S y → False) :
    (∀ i ∈ T, HighAt G S i) ∧ CliqueOn G T ∧
    degIn G S x = 4 ∧ degIn G S y = 4 := by
  have few : degIn G S x + degIn G S y ≤ 9 := by
    by_contra! gt
    have := h.frame.cap _ p.sx
    have := h.frame.cap _ p.sy
    have hx : HighAt G S x := ⟨p.sx,by omega⟩
    have hy : HighAt G S y := ⟨p.sy,by omega⟩
    exact twoHigh hx hy
  obtain ⟨c,l,r⟩ := h.crit.colour_proper p.away
  obtain ⟨d,hc,e,_⟩ := p.extend few (FourOn.mk l r)
  have hi := fun i m => (p.tight h.crit h.frame conn hc e i m).1
  have cl : CliqueOn G T := by
    intro i m j n ne
    have reach := conn i m j n
    suffices ∀ k, Reach G T i k → i ≠ k → G.Adj i k from this j reach ne
    intro k w
    induction w with
    | refl => exact fun e => (e rfl).elim
    | @tail u v path step ih =>
      intro diff
      by_cases iu : i = u
      · exact iu.symm ▸ step.1
      exact h.frame.cluster (hi i m) (hi v step.2) (hi u (Reach.mem path m)) diff (ih iu) step.1.symm
  have small {z w} (sz : z ∈ S) (sw : w ∈ S) (l : ∀ i ∈ T, G.Adj z i)
      (r : ∀ i ∈ T, G.Adj w i) (neq : w ≠ z) : degIn G S z = 4 := by
    by_contra bad
    have hz : HighAt G S z := ⟨sz,by have := h.frame.cap z sz; have := h.crit.min_degree sz; omega⟩
    have zo : z ∉ T := fun m => (l z m).ne rfl
    have wo : w ∉ insert z T := by
      simp [neq,show w ∉ T from fun m => (r w m).ne rfl]
    obtain ⟨a,ma,b,mb,diff⟩ := one_lt_card.mp (show 1 < T.card by rw [p.size]; decide)
    exact diff (h.frame.single (Q := insert z T) (by simpa using And.intro hz hi)
      (by rw [card_insert_of_notMem zo,p.size]) (extend_clique cl l) w sw wo
      a (mem_insert_of_mem ma) b (mem_insert_of_mem mb) (r a ma) (r b mb))
  exact ⟨hi,cl,small p.sx p.sy p.l p.r p.ne.symm,small p.sy p.sx p.r p.l p.ne⟩


theorem triangle (h : Least G S) (cl : CliqueOn G T) :
    (∀ i ∈ T, HighAt G S i) ∧ degIn G S x = 4 ∧ degIn G S y = 4 := by
  have a := p.shape h (clique_two_conn cl).1 (fun hx hy =>
    h.non (descend h.crit h.frame h.ih (expose h.crit h.frame hx hy p.ne p.sub p.size cl p.l p.r)))
  exact ⟨a.1,a.2.2⟩

end Common
end BK9.V3.Agreement
