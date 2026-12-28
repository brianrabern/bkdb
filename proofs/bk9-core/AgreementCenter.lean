import AgreementReplace

/-! Use both replacement edges at the same time at a fan. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R D : Finset V} {x y u v t : V}

theorem Least.twoEdges (h : Least G S) (sub : R ⊂ S)
    (mx : x ∈ R) (my : y ∈ R) (mu : u ∈ R) (mv : v ∈ R)
    (xy : x ≠ y) (uv : u ≠ v) (xu : x ≠ u) (xv : x ≠ v) (yu : y ≠ u) (yv : y ≠ v)
    (a : SafeEnd G S R x u) (b : SafeEnd G S R u x)
    (d : SafeEnd G S R y v) (e : SafeEnd G S R v y) :
    ∃ c, FourOn G R c ∧ c x ≠ c u ∧ c y ≠ c v := by
  let M : SimpleGraph V := {
    Adj i j := (i = x ∧ j = u) ∨ (i = u ∧ j = x) ∨ (i = y ∧ j = v) ∨ (i = v ∧ j = y)
    symm := by constructor; intro i j; tauto
    loopless := by constructor; intro i; simp; grind }
  have p : Replacement G M S R := by
    constructor
    · constructor
      intro i j k _ _ _ l r
      simp only [M] at l r
      grind
    intro i j _ _ l
    rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  obtain ⟨c,f,g⟩ := h.replace sub p
  exact ⟨c,⟨f,fun _ m _ n l => g _ m _ n (.inl l)⟩,
    g _ mx _ mu (.inr (.inl ⟨rfl,rfl⟩)),g _ my _ mv (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))⟩

namespace Fan
variable (f : Fan G S D t) (h : Least G S)
include f h

theorem obstruction (a : x ∈ mates G S D t) (b : y ∈ mates G S D t)
    (xy : x ≠ y) (hx : HighAt G S x) (hy : HighAt G S y)
    (lu : u ∈ lowPart G 4 S) (lv : v ∈ lowPart G 4 S) (uv : u ≠ v)
    (nu : u ∈ anchors G ((S \ D) \ {t}) t) (nv : v ∈ anchors G ((S \ D) \ {t}) t) :
    DoubleAt G S u x ∨ DoubleAt G S v y := by
  by_contra! bad
  let R := (S \ D) \ {t}
  have sub : R ⊂ S := ⟨sdiff_subset.trans sdiff_subset,fun inc =>
    (mem_sdiff.mp (inc (mem_sdiff.mp f.sx).1)).2 (mem_singleton_self _)⟩
  have cap := reserve sub.1
    (show D ⊆ anchors G S t from fun i m => mem_anchors.mpr ⟨f.sub m,f.all i m⟩)
    (disjoint_sdiff.symm.mono_left sdiff_subset)
  have ts := (mem_sdiff.mp f.sx).1
  have := h.frame.cap _ ts
  have := f.size
  have two : anchors G R t = {u,v} := eq_of_subset_of_card_le
    (insert_subset nu (singleton_subset_iff.mpr nv))
    (by rw [card_pair uv]; change degIn G R t ≤ 2; omega) |>.symm
  have small {i} (l : i ∈ lowPart G 4 S) (n : i ∈ anchors G R t) : degIn G R i ≤ 3 := by
    have z := reserve sub.1
      (singleton_subset_iff.mpr (mem_anchors.mpr ⟨ts,(mem_anchors.mp n).2.symm⟩))
      (show Disjoint R {t} from disjoint_sdiff.symm)
    rw [card_singleton] at z
    have := (mem_filter.mp l).2
    omega
  have four {i} (m : i ∈ mates G S D t) : degIn G R i ≤ 4 := by
    apply (degIn_mono (G := G) (show R ⊆ S \ D from sdiff_subset) _).trans
    have sum := degIn_union (G := G) (disjoint_sdiff (s := D) (t := S)) i
    rw [union_sdiff_of_subset f.sub,f.once h m] at sum
    have := h.frame.cap i (mem_sdiff.mp (Fan.mem m).1).1
    omega
  have diff {i j} (hi : HighAt G S i) (lj : j ∈ lowPart G 4 S) : i ≠ j := by
    rintro rfl
    have := hi.2
    have := (mem_filter.mp lj).2
    omega
  have pin := f.away h a b xy
  obtain ⟨c,g,l,r⟩ := h.twoEdges sub pin.1 pin.2.1 (mem_anchors.mp nu).1 (mem_anchors.mp nv).1
    xy uv (diff hx lu) (diff hx lv) (diff hy lu) (diff hy lv)
    (.inr ⟨four a,hx,lu,bad.1⟩) (.inl (small lu nu)) (.inr ⟨four b,hy,lv,bad.2⟩) (.inl (small lv nv))
  obtain ⟨w,m,eq⟩ := f.cover h a g
  rw [two,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl
  · exact l eq.symm
  exact r ((pin.2.2.2 _ g).symm.trans eq.symm)

theorem nonisolated (ht : HighAt G S t)
    (small : ∀ A : Finset V, (∀ i ∈ A, HighAt G S i) → CliqueOn G A → A.card ≠ 4) :
    ∃ u ∈ S, G.Adj t u ∧ HighAt G S u := by
  by_contra! no
  obtain ⟨x,m,y,n,d,hx,hy⟩ := f.highPair h
  have eq : anchors G ((S \ D) \ {t}) t = anchors G (S \ D) t := by
    ext i
    simp only [mem_anchors,mem_sdiff,mem_singleton]
    exact ⟨fun r => ⟨r.1.1,r.2⟩,fun r => ⟨⟨r.1,r.2.ne.symm⟩,r.2⟩⟩
  have size : 1 < #(anchors G ((S \ D) \ {t}) t) := by
    rw [eq]
    change 1 < degIn G (S \ D) t
    have sum := degIn_union (G := G) (disjoint_sdiff (s := D) (t := S)) t
    have full : anchors G D t = D := Subset.antisymm (filter_subset ..)
      (fun i m => mem_anchors.mpr ⟨m,f.all i m⟩)
    rw [union_sdiff_of_subset f.sub,ht.2,degIn,full,f.size] at sum
    omega
  obtain ⟨v,nv⟩ := card_pos.mp (show 0 < #(anchors G ((S \ D) \ {t}) t) by omega)
  obtain ⟨u,nu,uv⟩ := exists_mem_ne size v
  have low {i} (k : i ∈ anchors G ((S \ D) \ {t}) t) : i ∈ lowPart G 4 S := by
    obtain ⟨b,g⟩ := mem_anchors.mp k
    have s := (mem_sdiff.mp (mem_sdiff.mp b).1).1
    have ne : degIn G S i ≠ 5 := fun e => no i s g ⟨s,e⟩
    have := h.crit.min_degree s
    have := h.frame.cap _ s
    exact mem_filter.mpr ⟨s,by omega⟩
  have clean {i j} : ¬ DoubleAt G S i j := by
    rintro ⟨Q,k,z,l,_⟩
    exact small Q k l z
  exact (f.obstruction h m n d hx hy (low nu) (low nv) uv nu nv).elim clean clean

end Fan
end BK9.V3.Agreement
