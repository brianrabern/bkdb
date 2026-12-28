import AgreementTileTest
import AgreementIsolated

/-! A structural covering problem on the highs. Each test calls only
a contact count and the block decomposition of one low component. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

open Reopen.Door.Clear.Tri Reopen.Door.Clear.Tri.Signed Column Static

def Box (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V)
    (p : Finset V → Prop) (c : V → ℕ) :=
  ∀ k < 4, Accept G D p (colorSet (S \ lowPart G 4 S) c k)

def BoxCover (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset V → Finset V → Prop) :=
  let L := lowPart G 4 S
  let C := components G L
  (∀ D ∈ C, Layout G D (P D)) ∧
  (∀ c, FourOn G (S \ L) c → ∃ D ∈ C, Box G S D (P D) c) ∧
  (∀ D ∈ C, ∃ c, FourOn G (S \ L) c ∧ ∀ A ∈ C, A ≠ D → ¬Box G S A (P A) c)

theorem criticalBox (h : CriticalOn G S) (m : D ∈ components G (lowPart G 4 S))
    {p : Finset V → Prop} (t : Layout G D p) (hc : FourOn G (S \ lowPart G 4 S) c) :
    Rejects G S D c ↔ Box G S D p c := by
  let T := lowPart G 4 S
  have sub : T ⊆ S := filter_subset ..
  have a := (district sub (fun _ n => (mem_filter.mp n).2.le) m).2
  have ne : D.Nonempty := by
    obtain ⟨i,n,rfl⟩ := mem_image.mp m
    exact ⟨i,inRegion.mpr .refl⟩
  have seed : ∃ L, Column.Stuck G D L := by
    obtain ⟨g,b,l⟩ := h.colour_proper (sdiff_ssubset (a.inside.trans sub) ne)
    refine ⟨residual G S D g,fun _ n => residual_degree a.inside g _ n,?_⟩
    intro good
    obtain ⟨f,k,_⟩ := restore (show FourOn G (S \ D) g from ⟨b,l⟩) good
    exact h.bad ⟨f,k.bound,k.valid⟩
  have test := exactTest a t seed (fun _ n => (mem_filter.mp (a.inside n)).2) hc.bound
  constructor
  · intro no
    apply test.mp
    intro good
    obtain ⟨k,b,o⟩ := a.oneColour hc.bound good
    exact no k b o
  exact fun ok k _ opens => test.mpr ok (opens c (fun _ _ _ _ => Iff.rfl))

theorem criticalCover (h : CriticalOn G S) : ∃ P, BoxCover G S P := by
  let T := lowPart G 4 S
  have get (D) (n : D ∈ components G T) : ∃ p, Layout G D p := by
    obtain ⟨i,m,rfl⟩ := mem_image.mp n
    obtain ⟨w,b,_⟩ := rooted (linked (G := G) m) i (inRegion.mpr .refl) 0
    exact layout b
  choose! P layouts using get
  obtain ⟨cov,privateClaim⟩ := irredundant h
  refine ⟨P,layouts,?_,?_⟩
  · intro c hc
    obtain ⟨D,m,k⟩ := cov c hc
    exact ⟨D,m,(criticalBox h m (layouts D m) hc).mp k⟩
  intro D m
  obtain ⟨c,hc,o⟩ := privateClaim D m
  exact ⟨c,hc,fun A n d k => o A n d ((criticalBox h n (layouts A n) hc).mpr k)⟩

/-- Open exclusion problem. Only the graph, counts, paths, and
partitions of the highs are involved. -/
structure TileObstruction (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop where
  frame : Frame G S
  lower : ∀ i ∈ S, 4 ≤ degIn G S i
  connected : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ConnOn G ((S.erase i).erase j)
  split : ¬ConnOn G (lowPart G 4 S)
  noFive : ∀ A ⊆ S, A.card = 5 → ¬CliqueOn G A
  fork : ∃ i ∈ lowPart G 4 S, 3 ≤ degIn G (highs G S) i
  shared : ∀ i ∈ lowPart G 4 S, 3 ≤ degIn G (highs G S) i →
    ∀ D ⊆ lowPart G 4 S, ConnOn G D → i ∈ D →
    ∀ y, HighAt G S y → G.Adj i y →
    ∃ j ∈ lowPart G 4 S, j ∉ D ∧ ∃ u, HighAt G S u ∧ Near G y u ∧ G.Adj u j
  cost : ∀ D ⊆ lowPart G 4 S, ConnOn G D → ∀ i ∈ D, ∀ A ⊆ anchors G (highs G S) i,
    (∀ u ∈ A, ∀ v ∈ A, u ≠ v → ¬ G.Adj u v) →
    A.card ≤ (components G (lowPart G 4 S \ D)).card + 1
  isolated : ∀ x ∈ lowPart G 4 S, (∀ i ∈ lowPart G 4 S, ¬G.Adj x i) →
    ¬ ConnOn G (lowPart G 4 S \ {x})
  cover : ∃ P, BoxCover G S P

theorem Least.tileObstruction (h : Least G S) : TileObstruction G S := by
  have t := h.obstruction
  exact ⟨t.frame,t.lower,t.connected,t.split,fun _ s n g => h.noFive s n g,t.fork,
    t.sharing,fun _ l k _ m _ s => h.cost l k m s,fun _ m => h.isolated m,criticalCover h.crit⟩

/-- The formal contradiction skeleton. The premise is open. -/
theorem of_no_tile_cover
    (exclude : ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (W : Finset V),
      ¬TileObstruction H W)
    (crit : CriticalOn G S) (f : Frame G S) : FiveOreOn G S := by
  have all (n : ℕ) : Smaller V n := by
    induction n with
    | zero => intro _ _ _ m; omega
    | succ n ih =>
      intro H inst W size ch fh
      by_contra no
      have p : Least H W := ⟨ch,fh,fun J _ A k => ih J A (by omega),no⟩
      exact exclude H W p.tileObstruction
  exact all (S.card+1) G S (by omega) crit f

end BK9.V3.Agreement
