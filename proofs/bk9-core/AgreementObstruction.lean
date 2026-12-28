import AgreementUnique

/-! Assemble the contradiction argument up to an explicit covering
problem. No claim that the final nonexistence statement is proved. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

open Reopen.Door.Clear.Tri Static

def Rejects (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V) (c : V → ℕ) :=
  ∀ k < 4, ¬ Opens G S (lowPart G 4 S) D c k

def Irredundant (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  (∀ c, FourOn G (S \ lowPart G 4 S) c →
    ∃ D ∈ components G (lowPart G 4 S), Rejects G S D c) ∧
  (∀ D ∈ components G (lowPart G 4 S), ∃ c, FourOn G (S \ lowPart G 4 S) c ∧
    ∀ A ∈ components G (lowPart G 4 S), A ≠ D → ¬Rejects G S A c)

theorem irredundant (h : CriticalOn G S) : Irredundant G S := by
  let T := lowPart G 4 S
  have sub : T ⊆ S := filter_subset ..
  have lo (i) (m : i ∈ T) : degIn G S i ≤ 4 := (mem_filter.mp m).2.le
  constructor
  · intro c hc
    by_contra! no
    apply h.bad
    apply (cover_iff sub lo).mpr
    refine ⟨c,hc,fun A m => ?_⟩
    by_contra! fail
    exact no A m fail
  intro D m
  have pos : D.Nonempty := by
    obtain ⟨i,n,rfl⟩ := mem_image.mp m
    exact ⟨i,inRegion.mpr .refl⟩
  have p := district sub lo m
  obtain ⟨f,l,r⟩ := h.colour_proper (sdiff_ssubset (p.2.inside.trans sub) pos)
  have inc : S \ T ⊆ S \ D := sdiff_subset_sdiff Subset.rfl p.2.inside
  have g : FourOn G (S \ T) f := ⟨fun _ a => l _ (inc a),fun _ a _ b => r _ (inc a) _ (inc b)⟩
  refine ⟨f,g,fun A a ne bad => ?_⟩
  have q := district sub lo a
  have alt := q.apart p ne
  have keep : A ⊆ S \ D := fun _ n => mem_sdiff.mpr
    ⟨alt.ds n,Finset.disjoint_left.mp alt.dis n⟩
  have good : ListCol G A (residual G S T f) := by
    refine ⟨f,fun i n => mem_sdiff.mpr ⟨mem_range.mpr (l _ (keep n)),?_⟩,
      fun _ n _ k => r _ (keep n) _ (keep k)⟩
    intro b
    obtain ⟨j,k,e⟩ := mem_image.mp b
    obtain ⟨w,t⟩ := mem_anchors.mp k
    exact r _ (inc w) _ (keep n) t.symm e
  obtain ⟨k,b,o⟩ := q.2.oneColour g.bound good
  exact bad k b o

/-- A purely structural and color-class obstruction. Its definition
mentions neither criticality, Ore composition nor a smaller-order hypothesis. -/
structure Obstruction (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop where
  frame : Frame G S
  lower : ∀ i ∈ S, 4 ≤ degIn G S i
  connected : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ConnOn G ((S.erase i).erase j)
  split : ¬ConnOn G (lowPart G 4 S)
  fork : ∃ i ∈ lowPart G 4 S, 3 ≤ degIn G (highs G S) i
  cover : Irredundant G S
  sharing : ∀ i ∈ lowPart G 4 S, 3 ≤ degIn G (highs G S) i →
    ∀ D ⊆ lowPart G 4 S, ConnOn G D → i ∈ D →
    ∀ y, HighAt G S y → G.Adj i y →
    ∃ j ∈ lowPart G 4 S, j ∉ D ∧ ∃ u, HighAt G S u ∧ Near G y u ∧ G.Adj u j
  budget : ∀ D ⊆ lowPart G 4 S, ConnOn G D → ∀ c, FourOn G (S \ D) c →
    ∃ K ⊆ range 4, K.card ≤ (components G (lowPart G 4 S \ D)).card ∧
      ∀ i ∈ D, CliqueOn G (FreeContacts G S c K i)
  paths : (∀ D ⊆ lowPart G 4 S, ConnOn G D →
    ∀ i ∈ lowPart G 4 S, i ∈ S \ D → Around G S D i) ∨ ∃ W, MinimalPins G S W

theorem Least.obstruction (h : Least G S) : Obstruction G S := by
  refine ⟨h.frame,fun _ m => h.crit.min_degree m,
    fun _ m _ n => h.connected m n,h.disconnectedLows,h.fork,irredundant h.crit,
    fun _ l k _ s t m _ e => h.shared l k s t m e,fun _ l t _ => h.budget l t,?_⟩
  by_cases pin : ∃ W, MinimalPins G S W
  · exact .inr pin
  exact .inl fun _ l t _ m n => (h.aroundOrPins l t m n).resolve_right pin

/-- Conditional only. The missing theorem is the argument 'exclude'. -/
theorem of_no_obstruction
    (exclude : ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (W : Finset V),
      ¬Obstruction H W)
    (crit : CriticalOn G S) (f : Frame G S) : FiveOreOn G S := by
  have all (n : ℕ) : Smaller V n := by
    induction n with
    | zero => intro _ _ _ m; omega
    | succ n ih =>
      intro H inst W size ch fh
      by_contra no
      have p : Least H W := ⟨ch,fh,fun J _ A k => ih J A (by omega),no⟩
      exact exclude H W p.obstruction
  exact all (S.card+1) G S (by omega) crit f

end BK9.V3.Agreement
