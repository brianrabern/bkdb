import BoundaryEndTree

/-! # An end with two incoming singles cannot change just one -/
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

open Projection ThreeEdges.Cut
variable {I J W : Finset V}

def Reply (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V) (c : V → ℕ)
    (y x : V) (a : ℕ) :=
  ∃ f, FourOn G (S \ D) f ∧ f y = a ∧ ∀ v ∈ ports G (hi G S) D, v ≠ x → v ≠ y → f v = c v

theorem Reply.equation (h : Reply G S D c y x a) (b : Base G S D) (d : Component G Ll D)
    (p : FourOn G (S \ D) c) (i : y ∈ Hh) (j : x ∈ Hh) (ne : y ≠ x) :
    ∃ F, a < 4 ∧ ∀ w, Balanced G w D → ∀ u : ℕ, u < 4 →
      (if c y = u then weight G D w y else 0) + (if c x = u then weight G D w x else 0) =
      (if a = u then weight G D w y else 0) + (if F = u then weight G D w x else 0) := by
  obtain ⟨f,q,l,g⟩ := h
  refine ⟨f x,l ▸ q.bound _ (b.outside i),fun w t u hu => ?_⟩
  have law := exterior b.crit b.low b.ne t
  have eq := law.local_sum p q (insert_subset (b.outside i) (singleton_subset_iff.mpr (b.outside j)))
    (fun v e o m => by
      simp only [mem_insert,mem_singleton,not_or] at o
      have hit : ∃ k ∈ D, G.Adj k v := by
        by_contra! miss
        exact m (sum_eq_zero fun _ r => ite_eq_right (miss _ r))
      obtain ⟨u,l,r⟩ := hit
      by_cases hi : v ∈ Hh
      · exact Eq.symm (g v (mem_filter.mpr ⟨hi,degIn_pos_iff.mpr ⟨u,l,r.symm⟩⟩) o.2 o.1)
      exact False.elim (hi (mem_sdiff.mpr ⟨(mem_sdiff.mp e).1,fun low => (mem_sdiff.mp e).2 (d.closed _ l _ low r)⟩))) hu
  simpa only [sum_insert (show y ∉ ({x} : Finset V) by simp [ne]),sum_singleton,l] using eq

theorem Reply.compare (h : Reply G S D c y x a) (b : Base G S D) (d : Component G Ll D)
    (p : FourOn G (S \ D) c) (i : y ∈ Hh) (j : x ∈ Hh) (ne : y ≠ x)
    (n : c y ≠ a) (t : Balanced G w D) (nz : weight G D w y ≠ 0) :
    (c y = c x ∧ weight G D w y = -weight G D w x) ∨
    (a = c x ∧ weight G D w y = weight G D w x) := by
  obtain ⟨_,k,f⟩ := h.equation b d p i j ne
  exact two_changes nz (p.bound _ (b.outside i)) k n (f w t)

theorem end_lock (t : Terminal G S C) (m : Core G S) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (pair : TwoPieces G S) (r : EndTree G S D L C)
    (size : (entry G S C D).card = 2) (i : y ∈ entry G S C D)
    (p : FourOn G (S \ D) c) (n : c y ≠ a)
    (all : ∀ x ∈ endsIn G S C D, Reply G S D c y x a) : False := by
  have d := t.members D r.mem
  have b : Base G S D := ⟨m.crit,d.sub,d.nonempty,fun _ j => (tri _ j).le⟩
  have j := (mem_filter.mp (mem_sdiff.mp i).1).1
  have off := (mem_sdiff.mp i).2
  obtain ⟨P,k,e,_⟩ := t.outside m tri pair r.mem i
  obtain ⟨w,g,nz⟩ := (t.cross m.degree tri r.mem k e).2.2
  obtain ⟨x,h⟩ := r.some
  have info (x) (h : x ∈ endsIn G S C D) := (all _ h).compare b d p j
    (mem_filter.mp h).1 (by rintro rfl; contradiction) n g nz
  have nx : weight G D w x ≠ 0 := by rcases info x h with v|v <;> omega
  have eq : endsIn G S C D = {x} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨h,fun z l => ?_⟩
    by_contra ne
    have ne : z ≠ x := ne
    have ix := (mem_filter.mp h).1
    obtain ⟨u,nu,q⟩ := b.choice p ix
    obtain ⟨_,_,_,f⟩ := mem_filter.mp h
    have back := (r.back b.two h l).via d f.port ne.symm
    exact incompatible nz n nu (info x h) (info z l)
      (b.exchange p ix (mem_filter.mp l).1 ne.symm back g nx nu q)
  obtain ⟨z,l,zy⟩ := exists_mem_ne (show 1 < (entry G S C D).card by omega) y
  have entries : entry G S C D = {y,z} :=
    (eq_of_subset_of_card_le (insert_subset i (singleton_subset_iff.mpr l))
      (by rw [size,card_pair zy.symm])).symm
  obtain ⟨_,_,_,_,one⟩ := t.outside m tri pair r.mem l
  obtain ⟨v,ev⟩ := card_eq_one.mp (show (anchors G D z).card = 1 from one)
  have mem : v ∈ D := (mem_anchors.mp (by rw [ev]; simp : v ∈ anchors G D z)).1
  obtain ⟨f,bal,val,_⟩ := rooted d.conn d.nonempty _ mem
  have sign : weight G D f y = weight G D f x ∨ weight G D f y = -weight G D f x := by
    have diff : y ≠ x := fun a => off (a ▸ h)
    obtain ⟨_,_,laws⟩ := (all x h).equation b d p j (mem_filter.mp h).1 diff
    have u := laws _ bal _ (p.bound _ (b.outside j))
    have v := laws _ g _ (p.bound _ (b.outside j))
    simp only [ite_eq_right n.symm] at u v
    split_ifs at u v <;> omega
  have sub : endsIn G S C D ⊆ ports G Hh D := by
    intro x j
    obtain ⟨_,_,_,a⟩ := mem_filter.mp j
    exact a.port
  have total := even_total b d bal
  unfold entry at entries
  rw [← sum_sdiff sub,entries,eq,sum_singleton,sum_insert (by simp [zy.symm]),
    sum_singleton,one_weight ev,val] at total
  omega

end ReturnTree
end ThreeEdges.Boundary
