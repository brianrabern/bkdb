import AgreementTrio
import AgreementBridge

/-! Both choices at the center are necessary. An agreement also keeps
all four remaining incidences away from every reachable low vertex. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G H : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel H.Adj] {S R X T U : Finset V} {x y z v : V}

omit [Fintype V] in
theorem Fan.choice (p : Fan G S T x) (h : Least G S)
    (m : v ∈ anchors G ((S \ T) \ {x}) x) :
    ∃ c, FourOn G ((S \ T) \ {x}) c ∧
      (∀ y ∈ mates G S T x, c y = c v) ∧
      ∀ w ∈ anchors G ((S \ T) \ {x}) x, c w = c v → w = v := by
  let R := (S \ T) \ {x}
  obtain ⟨vr,e⟩ := mem_anchors.mp m
  have sub : R ⊆ S := sdiff_subset.trans sdiff_subset
  have sx := (mem_sdiff.mp p.sx).1
  obtain ⟨c,b,k⟩ := h.crit.edge x sx v (sub vr) e
  have keep {i j} (a : i ∈ S) (d : j ∈ S) (g : G.Adj i j)
      (no : ¬ ((i = x ∧ j = v) ∨ (i = v ∧ j = x))) : c i ≠ c j := by
    exact k _ a _ d (deleteEdges_adj.mpr ⟨g,fun eq =>
      no (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp eq))⟩)
  have eq : c x = c v := by
    by_contra diff
    apply h.crit.bad
    refine ⟨c,b,fun i a j d g => ?_⟩
    by_cases pair : (i = x ∧ j = v) ∨ (i = v ∧ j = x)
    · rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact diff
      exact Ne.symm diff
    exact keep a d g pair
  have nx {i} (a : i ∈ R) : i ≠ x := by simpa using (mem_sdiff.mp a).2
  have out : FourOn G R c :=
    ⟨fun i a => b i (sub a),fun i a j d g => keep (sub a) (sub d) g
      (by have := nx a; have := nx d; tauto)⟩
  have xt := (mem_sdiff.mp p.sx).2
  have vt := (mem_sdiff.mp (mem_sdiff.mp vr).1).2
  have inj : Set.InjOn c ↑T := by
    intro i a j d same
    by_contra ne
    exact keep (p.sub a) (p.sub d) (p.cl _ a _ d ne)
      (by intro f; rcases f with ⟨rfl,_⟩|⟨rfl,_⟩; exact xt a; exact vt a) same
  have full : insert (c x) (T.image c) = range 4 := by
    apply eq_of_subset_of_card_le (insert_subset (mem_range.mpr (b _ sx))
      (image_subset_iff.mpr (fun i a => mem_range.mpr (b i (p.sub a)))))
    have no : c x ∉ T.image c := by
      intro l
      obtain ⟨i,a,f⟩ := mem_image.mp l
      exact keep sx (p.sub a) (p.all _ a) (by grind) f.symm
    rw [card_insert_of_notMem no,card_image_of_injOn inj,p.size,card_range]
  refine ⟨c,out,?_,?_⟩
  · intro y a
    have hit : c y ∈ insert (c x) (T.image c) := by
      rw [full]; exact mem_range.mpr (b _ (mem_sdiff.mp (Fan.mem a).1).1)
    rcases mem_insert.mp hit with same|l
    · exact same.trans eq
    obtain ⟨i,t,f⟩ := mem_image.mp l
    obtain ⟨z,n,g⟩ := p.row _ t
    have same : c y = c z := by
      by_cases ne : y = z
      · rw [ne]
      exact (p.away h a n ne).2.2.2 c out
    have zm := Fan.mem n
    exact (keep (p.sub t) (mem_sdiff.mp zm.1).1 g.symm
      (by intro r; rcases r with ⟨rfl,_⟩|⟨rfl,_⟩; exact xt t; exact vt t)
      (f.trans same)).elim
  intro w a f
  obtain ⟨wr,g⟩ := mem_anchors.mp a
  by_contra ne
  exact keep sx (sub wr) g (by have := e.ne; tauto) (eq.trans f.symm)

namespace Witness
variable (p : Witness G H S R X x y)
include p

/- If a low is retained, all its old neighbors are retained. -/
omit [Fintype V] in
theorem closed {i j} (a : i ∈ X) (l : i ∈ lowPart G 4 S) (s : j ∈ S)
    (e : G.Adj i j) : j ∈ X := by
  have d := (mem_filter.mp l).2
  have ix : i ≠ x := by rintro rfl; have := p.hx.2; omega
  have iy : i ≠ y := by rintro rfl; have := p.hy.2; omega
  have eq := eq_of_subset_of_card_le (p.old a ix iy) (d.le.trans (p.crit.min_degree a))
  have m : j ∈ anchors G S i := mem_anchors.mpr ⟨s,e⟩
  rw [← eq] at m
  exact (mem_anchors.mp m).1

theorem remote (low : U ⊆ lowPart G 4 S) (cn : ConnOn G U)
    (m : v ∈ U) (s : z ∈ S) (o : z ∉ R) (e : G.Adj v z) :
    Disjoint (anchors G R x) U := by
  apply Finset.disjoint_left.mpr
  intro i a b
  have h : i ∈ anchors H X x := by rw [p.saturated.2]; exact mem_insert_of_mem a
  have im := (mem_anchors.mp h).1
  have reach {j} (r : Reach G U i j) : j ∈ U → j ∈ X := by
    induction r with
    | refl => exact fun _ => im
    | @tail w t q f ih =>
      intro tU
      have wU := Reach.mem q b
      exact p.closed (ih wU) (low wU) (mem_filter.mp (low tU)).1 f.1
  exact o (p.xr (p.closed (reach (cn _ b _ m) m) (low m) s e))
end Witness

end BK9.V3.Agreement
