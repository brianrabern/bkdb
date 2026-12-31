import BoundaryPivot

/-! # Eliminating a join from a conservation law -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

def combine (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (w u : V → ℤ) (y : V) :=
  u x * w y + w x * u y - (if G.Adj x y then w x * u x else 0)

namespace Projection

def total (U : Finset V) (w : V → ℤ) (c : V → ℕ) (a : ℕ) :=
  ∑ y ∈ U, if c y = a then w y else 0

variable {u : V → ℤ}

omit [DecidableEq V] in
theorem formula (x : V) (w u : V → ℤ) (U : Finset V) (c : V → ℕ) (a : ℕ) :
    total U (combine G x w u) c a =
      u x * total U w c a + w x * total U u c a -
        w x * u x * (∑ y ∈ anchors G U x, if c y = a then 1 else 0) := by
  simp only [total,anchors,sum_filter,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  unfold combine
  split_ifs <;> ring

theorem erase_total (j : x ∈ U) (eq : ∀ v, v ≠ x → c v = d v) :
    total U w c a = total (U.erase x) w d a + w x * (if c x = a then 1 else 0) := by
  unfold total
  rw [← sum_erase_add _ _ j]
  congr 1
  · exact sum_congr rfl fun _ i => by rw [eq _ (mem_erase.mp i).1]
  split <;> simp

theorem account (i : FreeAt G (R \ P) x) (sub : R ⊆ S) (l : P ⊆ Ll)
    (ne : P.Nonempty) (p : FourOn G R c) (h : Conserved G R w)
    (z : ∀ y ∈ P, w y = 0) (bal : Balanced G u P)
    (n : weight G P u x ≠ 0) (k : a < 4) :
    total ((R \ P).erase x) (combine G x w (weight G P u)) c a =
      weight G P u x * total R w c a + w x * (∑ v ∈ P, u v) - w x * weight G P u x := by
  let U := R \ P
  have red : total R w c a = total U w c a := by
    symm
    apply sum_subset sdiff_subset
    intro y j m
    have b : y ∈ P := by_contra fun q => m (mem_sdiff.mpr ⟨j,q⟩)
    simp [z _ b]
  have same : anchors G (U.erase x) x = anchors G U x := by
    ext y
    simp only [mem_anchors,mem_erase]
    exact ⟨fun b => ⟨b.1.2,b.2⟩,fun b => ⟨⟨b.2.ne.symm,b.1⟩,b.2⟩⟩
  rw [formula,same,red,erase_total (w := w) (c := c) (d := c) i.1 (fun _ _ => rfl)]
  by_cases nx : w x = 0
  · simp [nx]
  have hit : Sensitive G R P x := ⟨_,h,z,nx⟩
  obtain ⟨_,b,v,t⟩ := hit.choices sub l ne p i ⟨_,bal,n⟩
  have r : total U (weight G P u) (update c x b) a = ∑ v ∈ P, u v := v u bal a k
  rw [erase_total (d := c) i.1 (fun _ m => update_of_ne m _ _),update_self] at r
  rw [← r]
  have eq := congrArg (fun m : ℤ => w x * weight G P u x * m) (t a k)
  unfold U
  linear_combination -eq

theorem eliminate (i : FreeAt G (R \ P) x) (sub : R ⊆ S) (l : P ⊆ Ll)
    (inc : P ⊆ R) (ne : P.Nonempty) (h : Conserved G R w)
    (z : ∀ y ∈ P, w y = 0) (bal : Balanced G u P) (n : weight G P u x ≠ 0) :
    Conserved G ((R \ P).erase x) (combine G x w (weight G P u)) := by
  intro c d p q a k
  have ext := peel_step sub l inc ne i ⟨_,bal,n⟩
  obtain ⟨f,g,r⟩ := ext.back c p
  obtain ⟨j,m,t⟩ := ext.back d q
  have eq : total R w f a = total R w j a := h _ _ g m a k
  refine Eq.trans (sum_congr rfl fun y b => by rw [← r y b]) ?_
  refine Eq.trans ?_ (sum_congr rfl fun y b => by rw [← t y b])
  exact (account i sub l ne g h z bal n k).trans (by rw [eq]; exact (account i sub l ne m h z bal n k).symm)

#print axioms eliminate
end Projection
end ThreeEdges.Boundary
