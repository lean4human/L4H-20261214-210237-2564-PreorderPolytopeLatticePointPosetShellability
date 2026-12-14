import Mathlib

open scoped BigOperators

universe u

def wishpool_target_prop : Prop := by
  classical
  exact ∀ (E : Type u) [Fintype E] [Preorder E] [Nonempty E],
    let Vertex := Subtype (fun a : E → ℕ =>
      ∀ I : Finset E, (∀ ⦃x y : E⦄, x ≤ y → y ∈ I → x ∈ I) →
        ∑ x ∈ I, a x ≤ I.card)
    let Facet := {F : Finset Vertex //
      IsMaxChain (fun a b : Vertex => a.val ≤ b.val) (F : Set Vertex)}
    Finite Facet ∧
    Nonempty Facet ∧
    (∀ F : Facet, F.val.card = Fintype.card E + 1) ∧
    ∃ earlier : Facet → Facet → Prop,
      IsStrictTotalOrder Facet earlier ∧
      ∀ ⦃F G : Facet⦄, earlier F G →
        ∃ H : Facet, earlier H G ∧
          ∃ z ∈ G.val, z ∉ F.val ∧ H.val ∩ G.val = G.val.erase z
