import Hyper.FourColour
import Hyper.XSelect
import Hyper.CliqueRemovable
import Hyper.O5Reduction
import Hyper.CliqueMany
import Hyper.CliqueSingle

/-!
# The matching theorem (v3 note A-020), hypergraph form

`hyperMatching : HyperMatching V`: a well-formed hypergraph that is not 5-colourable, has a
removable vertex, has all removable vertices of degree at most six, and in which no removable
vertex of degree six has two ordinary neighbours that are removable of degree six, contains an
ordinary six-clique.

Induction on the number of vertices.  A-020 §1 chooses the independent set `X` (`exists_xsel`);
the four-colour lemma A-019 §1 (`four_colour`) gives a five-clique or an `O₅` component in the
remainder.  The `O₅` case is A-019 §2 (`o5_reduction`).  The five-clique is all removable
(`k5_all_removable`); its set of contacts has at most one member (A-020 §2, `tails_card_le_one`)
and cannot have exactly one (A-020 §3, `tails_single_false`).
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

theorem matching_aux : ∀ (n : ℕ) (E : Finset (Finset V)), (verts E).card = n → MHyp E →
    HasK6 E := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E hn hM
    by_contra hK6
    have IH : IHyp E := fun E' hlt hM' => ih (verts E').card (hn ▸ hlt) E' rfl hM'
    obtain ⟨X, hX⟩ := exists_xsel hM
    rcases four_colour hX.ctx hX.exR with hK5 | hO5
    · obtain ⟨Q, hQc, hQ, hQr⟩ := k5_all_removable hX hK5
      have h1 := tails_card_le_one hM hK6 IH hQc hQ hQr
      have h2 := (tails_nonempty hM hQc hQ hQr).card_pos
      obtain ⟨w, hw⟩ := card_eq_one.mp (show (tails E Q).card = 1 by omega)
      exact tails_single_false hM hK6 IH hQc hQ hQr hw
    · exact o5_reduction hM hK6 IH hX hO5

/-- **The matching theorem** (A-020), with nothing assumed. -/
theorem hyperMatching : HyperMatching V := by
  intro E hwf hncol hex hdeg hmat
  exact matching_aux _ E rfl ⟨hwf, hncol, hex, hdeg, hmat⟩

end BK9.Hyper
