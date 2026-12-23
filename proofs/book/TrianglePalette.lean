import MatchingPalette

/-! # The exterior contacts of a low triangle must be matched pairs -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]

variable {H I Z : Finset V}

namespace SparseLows

structure Frame (F : SimpleGraph V) [DecidableRel F.Adj] (X T : Finset V) : Prop where
  crit : CriticalOn F X
  hi : ∀ v ∈ tops F X, degIn F X v = 5
  one : ∀ v ∈ tops F X, degIn F (tops F X) v ≤ 1
  small : degreeSum F (lowsOf F X) ≤ 8
  low : T ⊆ lowsOf F X
  size : T.card = 3
  cl : CliqueOn F T

namespace Frame
local notation "H" => tops F X
local notation "U" => lowsOf F X \ T
variable (p : Frame F X T)
include p

theorem room : degreeSum F (U) + 2 * crossing F (U) T ≤ 2 := by
  have sum : degreeSum F T = 6 := by
    have d : ∀ v ∈ T, degIn F T v = 2 := by
      intro v hv
      have := p.cl.degIn_add_one hv
      have := p.size
      omega
    rw [degreeSum,sum_congr rfl d,sum_const,nsmul_eq_mul,p.size]
    decide
  have := p.small
  have := sum_split F p.low
  omega

omit p in
theorem cover : X \ T ⊆ H ∪ (U) := by
  intro x hx
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  by_cases k : x ∈ lowsOf F X
  · exact mem_union_right _ (mem_sdiff.mpr ⟨k,b⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨a,k⟩)

theorem out (hx : x ∈ H) : x ∈ X \ T :=
  mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun k => (mem_sdiff.mp hx).2 (p.low k)⟩

omit p in
theorem avoid (hx : x ∈ U) : x ∉ H :=
  fun k => (mem_sdiff.mp k).2 (mem_sdiff.mp hx).1

theorem outside [Finite V] (hu : u ∈ T) (hx : x ∈ anchors F (X \ T) u) : x ∈ H := by
  by_contra no
  have m := p.room
  have xu := (mem_union.mp ((cover (F := F) (X := X) (T := T)) (mem_anchors.mp hx).1)).resolve_left no
  have edge : 1 ≤ crossing F (U) T := by
    have pos : 1 ≤ degIn F (U) u := card_pos.mpr ⟨x,mem_anchors.mpr ⟨xu,(mem_anchors.mp hx).2⟩⟩
    exact pos.trans (single_le_sum (f := degIn F (U)) (fun _ _ => Nat.zero_le _) hu)
  obtain ⟨c,hc⟩ : ∃ c, Paint F H c := two_of_matching p.one
  have empty : Paint F (U) (fun _ => 0) := by
    refine ⟨by intros; dsimp; decide,?_⟩
    intro a ha b hb e
    have := (angle e ha hb).2
    omega
  have col := palette hc empty (cover (F := F) (X := X) (T := T))
  have all : ∀ v ∈ T, 1 ≤ degIn F (U) v := by
    intro v hv
    obtain ⟨y,hy,eq⟩ := p.crit.contact_colour p.low p.cl col hu hv hx
    have yn : y ∉ H := by
      intro yh
      simp [mix,no,yh] at eq
      have := hc.1 _ yh
      omega
    exact card_pos.mpr ⟨y,mem_anchors.mpr ⟨(mem_union.mp
      ((cover (F := F) (X := X) (T := T)) (mem_anchors.mp hy).1)).resolve_left yn,(mem_anchors.mp hy).2⟩⟩
  have two : 3 ≤ crossing F (U) T := by simpa [crossing,p.size] using sum_le_sum all
  omega

theorem match_pair [Finite V] (hu : u ∈ T) :
    ∃ x ∈ H, ∃ y ∈ H, F.Adj x y ∧ F.Adj u x ∧ F.Adj u y := by
  have sum := degIn_union (G := F) (disjoint_sdiff (s := T) (t := X)) u
  have sub : T ⊆ X := p.low.trans (filter_subset ..)
  rw [union_sdiff_of_subset sub,(mem_filter.mp (p.low hu)).2] at sum
  have := p.cl.degIn_add_one hu
  have := p.size
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (show degIn F (X \ T) u = 2 by omega)
  have hx : x ∈ anchors F (X \ T) u := by simp [eq]
  have hy : y ∈ anchors F (X \ T) u := by simp [eq]
  have xh := p.outside hu hx
  have yh := p.outside hu hy
  refine ⟨x,xh,y,yh,?_,(mem_anchors.mp hx).2,(mem_anchors.mp hy).2⟩
  by_contra miss
  obtain ⟨c,hc⟩ : ∃ c, Paint F H c := two_of_matching p.one
  obtain ⟨g,hg,same⟩ := together p.one hc xh yh miss
  obtain ⟨d,hd,_⟩ := spare (F := F) («U» := lowsOf F X \ T) (x := u)
    (by have := p.room; omega) (by
      rintro ⟨v,hv,_,_,_,uv,_⟩
      exact avoid hv (p.outside hu (mem_anchors.mpr
        ⟨mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hv).1).1,(mem_sdiff.mp hv).2⟩,uv⟩)))
  have inj := p.crit.no_repetition p.low (clique_two_conn p.cl).1 (palette hg hd (cover (F := F) (X := X) (T := T))) hu
  exact ne (inj hx hy (by simp [mix,xh,yh,same]))

theorem blocked [Finite V] (hu : u ∈ T) (hv : v ∈ T) (xh : x ∈ H) (ux : F.Adj u x)
    (miss : ¬ F.Adj v x) :
    ∃ a ∈ U, ∃ b ∈ U, F.Adj a b ∧ F.Adj x a ∧ F.Adj x b := by
  by_contra no
  obtain ⟨d,hd,free⟩ := spare (by have := p.room; omega) no
  obtain ⟨c,hc⟩ : ∃ c, Paint F H c := two_of_matching p.one
  have col := palette hc hd (cover (F := F) (X := X) (T := T))
  let g (w : V) := if w = x then 3 else mix (H) c d w
  have safe {w} (hw : w ∈ X \ T) (xw : F.Adj x w) : g x ≠ g w := by
    simp only [g,ite_true,xw.ne.symm,ite_false]
    by_cases wh : w ∈ H
    · have := hc.1 w wh
      simp [mix,wh]
      omega
    have k := free w ((mem_union.mp ((cover (F := F) (X := X) (T := T)) hw)).resolve_left wh) xw
    simp [mix,wh,k]
  have good : FourOn F (X \ T) g := by
    constructor
    · intro w hw
      unfold g
      split
      · decide
      exact col.bound _ hw
    intro z hz w hw zw
    by_cases a : z = x
    · subst z
      exact safe hw zw
    by_cases b : w = x
    · subst w
      exact (safe hz zw.symm).symm
    simpa [g,a,b] using col.valid _ hz _ hw zw
  obtain ⟨y,hy,eq⟩ := p.crit.contact_colour p.low p.cl good hu hv
    (mem_anchors.mpr ⟨p.out xh,ux⟩)
  have yh := p.outside hv hy
  have ne : y ≠ x := fun k => miss (k ▸ (mem_anchors.mp hy).2)
  simp only [g,ne,ite_false,mix,yh,ite_true] at eq
  have := hc.1 y yh
  omega

end Frame
end SparseLows
end ThreeEdges.Support.Policy
