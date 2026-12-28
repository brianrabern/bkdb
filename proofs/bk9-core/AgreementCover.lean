import AgreementOneColour

/-! In a critical graph, remove a connected set of lows. Every
remaining low component can reserve one color simultaneously. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

open Reopen.Door.Clear.Tri Reopen.Door.Clear.Tri.Signed
variable {T : Finset V}

noncomputable def components (G : SimpleGraph V) (T : Finset V) :=
  T.image (region G T)

def Opens (G : SimpleGraph V) [DecidableRel G.Adj] (R T D : Finset V)
    (c : V → ℕ) (k : ℕ) :=
  ∀ d, Keeps G R T D c d k → ListCol G D (residual G R T d)

omit [Fintype V] in
theorem Piece.start (p : Piece G R T D) (hc : FourOn G R c) :
    ListCol G D (residual G R T c) := by
  have sub := p.inside.trans p.sub
  refine ⟨c,fun _ m => mem_sdiff.mpr ⟨mem_range.mpr (hc.bound _ (sub m)),?_⟩,
    fun _ a _ b => hc.valid _ (sub a) _ (sub b)⟩
  intro n
  obtain ⟨v,l,e⟩ := mem_image.mp n
  obtain ⟨k,g⟩ := mem_anchors.mp l
  exact hc.valid _ (mem_sdiff.mp k).1 _ (sub m) g.symm e

theorem certificates (sub : T ⊆ R) (lo : ∀ i ∈ T, degIn G R i ≤ 4)
    (hc : FourOn G R c) :
    ∃ f : Finset V → ℕ, ∀ A ∈ components G T, f A < 4 ∧ Opens G R T A c (f A) := by
  have one (A) (a : A ∈ components G T) :
      ∃ k < 4, Opens G R T A c k := by
    have p := (district sub lo a).2
    exact p.oneColour (fun _ m => hc.bound _ (mem_sdiff.mp m).1) (p.start hc)
  choose! f b g using one
  exact ⟨f,fun A a => ⟨b A a,g A a⟩⟩

theorem cover_iff (sub : T ⊆ R) (lo : ∀ i ∈ T, degIn G R i ≤ 4) :
    ColOn G R 4 ↔ ∃ c, FourOn G (R \ T) c ∧
      ∀ A ∈ components G T, ∃ k < 4, Opens G R T A c k := by
  constructor
  · rintro ⟨c,b,k⟩
    have hc : FourOn G R c := ⟨b,k⟩
    obtain ⟨f,g⟩ := certificates sub lo hc
    exact ⟨c,hc.restrict sdiff_subset (fun _ _ _ _ e => e),fun A m => ⟨_,g A m⟩⟩
  rintro ⟨c,hc,t⟩
  have good : ListCol G T (residual G R T c) := by
    apply byRegion
    intro A m
    obtain ⟨_,_,k⟩ := t _ m
    exact k c (fun _ _ _ _ => Iff.rfl)
  obtain ⟨d,g,_⟩ := restore hc good
  exact ⟨d,g.bound,g.valid⟩

theorem reserveColours (sub : T ⊆ R) (lo : ∀ i ∈ T, degIn G R i ≤ 4) (hc : FourOn G R c) :
    ∃ K ⊆ range 4, K.card ≤ (components G T).card ∧
      ∀ d, FourOn G (R \ T) d → (∀ j ∈ R \ T, ∀ k ∈ K, c j = k ↔ d j = k) →
        ∃ g, FourOn G R g ∧ ∀ i ∈ R \ T, g i = d i := by
  obtain ⟨f,k⟩ := certificates sub lo hc
  refine ⟨(components G T).image f,?_,card_image_le,?_⟩
  · intro i m
    obtain ⟨A,a,rfl⟩ := mem_image.mp m
    exact mem_range.mpr (k A a).1
  intro d hd same
  apply restore hd
  apply byRegion
  intro A m
  exact (k A m).2 d (fun _ _ _ n =>
    same _ (mem_anchors.mp n).1 _ (mem_image_of_mem f m))

end BK9.V3.Agreement
