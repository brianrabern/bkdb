import MarkedLow

/-! # Local witness inputs for XV §4

J,S are the witness M. K,R are its reduction N. G is the ambient graph.
The predicates below concern J, the original witness before reduction.
They are obligations on the partition construction at a single minimum.
-/

namespace BK9.V3.Slots.Displays
open Finset SimpleGraph HighLabels
variable {V N A : Type*} [DecidableEq V] {G J K : SimpleGraph V}
    {F : Restriction A N V} (D : Displays G F)
    {S R : Finset V} {P : Finset (Finset V)} {t : V → Finset V} {m : V → V}

/-- The carrier is the six or seven on the moving node. Among its
members on H the candidates are the occupied pool positions. -/
structure WitnessPlacement (s : A) (J : SimpleGraph V) [DecidableRel J.Adj]
    (S : Finset V) (P : Finset (Finset V)) : Prop where
  inside : S ⊆ F.H s
  fixed : ∀ {Q x n}, Q ∈ P → x ∈ Q → x ∉ F.family.pool n
  moving : ∀ {x}, OffHigh J S P x → ∃ n, F.family.high s n x
  terminal : ∀ {T x y}, LowTriangle J S T x y → D.pair s x y
  same : ∀ {x y n k}, OffHigh J S P x → y ∈ S → J.Adj x y → x ∈ F.family.pool n →
    y ∈ F.family.pool k → n = k
  touch : ∀ {x y n}, OffHigh J S P x → x ∈ F.family.pool n → y ∈ (F.site n).carrier →
    y ∈ F.H s → x ≠ y → y ∈ S ∧ J.Adj x y
  four : ∀ {x n}, OffHigh J S P x → x ∈ F.family.pool n →
    (F.site n).seven = false → 4 ≤ ((F.site n).carrier \ F.H s).card
  lone : LoneHighContact J S P
  protected_low : ∀ {p a b u}, p ∈ protectedSet J S P → OffHigh J S P a → OffHigh J S P b →
    J.Adj p a → J.Adj a b → u ∈ lowPart J 4 S → J.Adj p u →
    ∀ {x n}, OffHigh J S P x → x ∈ F.family.pool n → u ∉ (F.site n).carrier
  cap : ∀ {u a b c}, u ∈ lowPart J 4 S → a ≠ b → a ≠ c → b ≠ c →
    OffHigh J S P a → OffHigh J S P b → OffHigh J S P c →
    J.Adj u a → J.Adj u b → J.Adj u c →
    ∃ x ∈ ({a,b,c} : Finset V), ∃ n, x ∈ F.family.pool n ∧ u ∈ (F.site n).carrier

namespace WitnessPlacement
variable {D} [DecidableRel J.Adj] [DecidableRel K.Adj] {s : A}
    (q : D.WitnessPlacement s J S P) (p : ProtectedReduction J S P t m K R)
    {a b c u v x y i j k : V}
include q p

theorem visible [Fintype V] [Fintype N] [DecidableEq N]
    (untouched : ∀ {T x y}, LowTriangle K R T x y → Disjoint T (protectedSet J S P)) :
    D.Visible s K R :=
  ⟨fun _ h => q.moving (p.off h),
    fun hx hy e => q.same (p.off hx) (p.sub hy.1) ((p.restore_high hx hy).mp e),
    fun d => q.terminal (p.restore d (untouched d))⟩

theorem hit (hu : u ∈ lowPart K 4 R) (su : SeesThree K R u a b c)
    (out : u ∉ protectedSet J S P) :
    ∃ x ∈ ({a,b,c} : Finset V), ∃ n, x ∈ F.family.pool n ∧ u ∈ (F.site n).carrier := by
  have ur := (mem_filter.mp hu).1
  exact q.cap (p.restore_low hu out) su.ab su.ac su.bc
    (p.off su.ha.1) (p.off su.hb.1) (p.off su.hc.1)
    ((p.restore_tip ur out su.ha.1).mp su.ua) ((p.restore_tip ur out su.hb.1).mp su.ub)
    ((p.restore_tip ur out su.hc.1).mp su.uc)

theorem unmarked_three (hu : u ∈ lowPart K 4 R) (hv : v ∈ lowPart K 4 R) (uv : K.Adj u v)
    (su : SeesThree K R u a b c) (sv : SeesThree K R v i j k) :
    u ∉ protectedSet J S P := by
  intro mark
  obtain ⟨out,e,x,y,hx,hy,ux,xy⟩ := p.marked_three q.lone su hu hv uv mark
  obtain ⟨w,hw,n,member,hit⟩ := q.hit p hv sv out
  exact q.protected_low mark hx hy ux xy (p.restore_low hv out) e (p.off (sv.of_mem hw).1.1) member hit

end WitnessPlacement
end BK9.V3.Slots.Displays
