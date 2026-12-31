import BoundaryThreeChoices

/-! # Eliminating two components along a bypass -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

namespace ReturnTree
variable {C B : Finset (Finset V)}

open Projection

theorem omit_free (h : Conserved G R w) (p : FourOn G R c) (j : x ∈ R)
    (small : degIn G R x ≤ 2) : Conserved G (R.erase x) w := by
  have n : w x = 0 := by
    by_contra neq
    have := (h.rainbow p j neq (small.trans (by decide))).1
    omega
  have ext : Restores G R (R.erase x) := by
    rw [← sdiff_singleton_eq_erase]
    refine ⟨sdiff_subset,fun d q => ?_⟩
    have cn : ConnOn G {x} := by
      intro u a v b
      rw [mem_singleton.mp a,mem_singleton.mp b]
    obtain ⟨f,t,m⟩ := extend_patch (singleton_subset_iff.mpr j) cn
      (fun _ a => by rw [mem_singleton.mp a]; exact small.trans (by decide))
      (mem_singleton_self _) (small.trans (by decide)) q
    exact ⟨f,t,fun _ a => m _ (mem_sdiff.mp a).2⟩
  have eq (d) (q : FourOn G (R.erase x) d) (a) (k : a < 4) :
      total (R.erase x) w d a = total R w c a := by
    obtain ⟨g,l,b⟩ := ext.back _ q
    have z : total R w g a = total R w c a := h _ _ l p a k
    rw [erase_total (d := g) j (fun _ _ => rfl),n,zero_mul,add_zero] at z
    exact Eq.trans (sum_congr rfl fun v i => by rw [← b v i]) z
  exact fun _ _ m l a k => (eq _ m a k).trans (eq _ l a k).symm

variable {u z : V → ℤ}

theorem cover_three (e : Link G S U W v) (sub : R ⊆ S)
    (h : Conserved G R w) (zero : ∀ i ∈ U ∪ W, w i = 0)
    (bu : Balanced G u U) (bz : Balanced G z W)
    (p : FourOn G R c) (q : FourOn G (R \ (U ∪ W)) d) :
    Fits (R \ (U ∪ W)) w (total R w c) d ∨
    Fits (R \ (U ∪ W)) (weight G U u) (fun _ => ∑ i ∈ U, u i) d ∨
    Fits (R \ (U ∪ W)) (weight G W z) (fun _ => ∑ i ∈ W, z i) d := by
  let A := R \ (U ∪ W)
  by_cases left : ListCol G U (palette G A d)
  · by_cases right : ListCol G W (palette G A d)
    · left
      have gap (a) (i : a ∈ U) (b) (j : b ∈ W) : ¬G.Adj a b := fun t =>
        e.ne (e.left.unique e.right (e.left.closed _ i _ (e.right.sub j) t) j)
      obtain ⟨f,k,r⟩ := left
      obtain ⟨g,l,t⟩ := right
      have sol : ListCol G (U ∪ W) (residual G R (U ∪ W) d) := by
        refine ⟨fun v => if v ∈ U then f v else g v,fun v i => ?_,fun a i b j adj => ?_⟩
        · dsimp only
          split
          next m => exact k v m
          next m => exact l v ((mem_union.mp i).resolve_left m)
        dsimp only
        split_ifs with m o o
        · exact r _ m _ o adj
        · exact (gap _ m _ ((mem_union.mp j).resolve_left o) adj).elim
        · exact (gap _ o _ ((mem_union.mp i).resolve_left m) adj.symm).elim
        exact t _ ((mem_union.mp i).resolve_left m) _ ((mem_union.mp j).resolve_left o) adj
      obtain ⟨f',l',t'⟩ := finish_piece q sol
      intro a k
      refine Eq.trans ?_ (h _ _ l' p a k)
      refine Eq.trans (sum_congr rfl fun i j => by rw [← t' i j]) (sum_subset sdiff_subset ?_)
      intro i m n
      have g : i ∈ U ∪ W := by_contra fun o => n (mem_sdiff.mpr ⟨m,o⟩)
      simp [zero _ g]
    exact .inr (.inr (level_of_failure e.right.sub e.right.nonempty (sdiff_subset.trans sub)
      (disjoint_left.mpr fun _ i j => (mem_sdiff.mp i).2 (mem_union_right U j)) q right z bz))
  exact .inr (.inl (level_of_failure e.left.sub e.left.nonempty (sdiff_subset.trans sub)
    (disjoint_left.mpr fun _ i j => (mem_sdiff.mp i).2 (mem_union_left W j)) q left u bu))

theorem double (e : Link G S U W v) (sub : R ⊆ S)
    (h : Conserved G R w) (zero : ∀ i ∈ U ∪ W, w i = 0)
    (bu : Balanced G u U) (bz : Balanced G z W)
    (p : FourOn G R c) (i : v ∈ R \ (U ∪ W)) (small : degIn G (R \ (U ∪ W)) v ≤ 1)
    (n : w v ≠ 0) (a : weight G U u v ≠ 0) (b : weight G W z v ≠ 0) :
    Conserved G ((R \ (U ∪ W)).erase v)
      (triple G v w (weight G U u) (weight G W z)) := by
  have t (d) (q : FourOn G ((R \ (U ∪ W)).erase v) d) (j) (k : j < 4) :=
    triple_count i q small n a b (fun _ m => cover_three e sub h zero bu bz p m) k
  exact fun _ _ r s j k => (t _ r j k).trans (t _ s j k).symm

#print axioms double
end ReturnTree
end ThreeEdges.Boundary
