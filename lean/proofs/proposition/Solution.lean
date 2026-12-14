-- trureturing-ref: 50f87a5ea580d2bba98f99482c9e322ec52522fe
import Target
import D5.S3.Combinatorics.Poset.PreorderPolytope.PreorderShelling

open scoped BigOperators
open PreorderShelling

theorem wishpool_solution : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  intro E instFinite instPreorder instNonempty
  have point_eq :
      (fun a : E → ℕ => ∀ I : Finset E,
        (∀ ⦃x y : E⦄, x ≤ y → y ∈ I → x ∈ I) →
          ∑ x ∈ I, a x ≤ I.card) =
        (MatrixEhrhartZeta.Point 1 : (E → ℕ) → Prop) := by
    funext a
    apply propext
    unfold MatrixEhrhartZeta.Point
    constructor
    · intro h I hI
      simpa only [one_mul, mul_one] using h I (by intros; solve_by_elim)
    · intro h I hI
      simpa only [one_mul, mul_one] using h I (by intros; solve_by_elim)
  dsimp only
  rw [point_eq]
  let V := Vertex E
  let MaxChainFacet := {F : Finset V //
    IsMaxChain (fun a b : V => a.val ≤ b.val) (F : Set V)}
  let UpstreamFacet := Facet (orderComplex (E := E))
  have chooseWord (F : MaxChainFacet) : ∃ w : Word E, facet w = F.val := by
    obtain ⟨w, hw⟩ := (isMaxChain_iff_exists_word (F.val : Set V)).mp F.property
    refine ⟨w, Finset.coe_injective ?_⟩
    first | exact hw | exact hw.symm
  let toUpstream (F : MaxChainFacet) : UpstreamFacet :=
    wordFacetEquiv (Classical.choose (chooseWord F))
  have to_val (F : MaxChainFacet) : (toUpstream F).val = F.val := by
    rw [← wordFacetEquiv_symm_val (toUpstream F)]
    simpa only [toUpstream, Equiv.symm_apply_apply] using
      (Classical.choose_spec (chooseWord F))
  let fromUpstream (F : UpstreamFacet) : MaxChainFacet := ⟨F.val, by
    apply (isMaxChain_iff_exists_word (F.val : Set V)).mpr
    refine ⟨wordFacetEquiv.symm F, ?_⟩
    first
    | exact congrArg (fun G : Finset V => (G : Set V)) (wordFacetEquiv_symm_val F)
    | exact congrArg (fun G : Finset V => (G : Set V)) (wordFacetEquiv_symm_val F).symm⟩
  have to_injective : Function.Injective toUpstream := by
    intro F G h
    apply Subtype.ext
    simpa only [to_val] using congrArg (fun H : UpstreamFacet => H.val) h
  have to_from (F : UpstreamFacet) : toUpstream (fromUpstream F) = F :=
    Subtype.ext (to_val (fromUpstream F))
  have upstream := PreorderShelling.result
  unfold PreorderShelling.claim at upstream
  obtain ⟨finiteFacets, hasFacet, facetSize, earlier, order, ridge⟩ := @upstream E _ _
  letI : Finite UpstreamFacet := finiteFacets
  letI : IsStrictTotalOrder UpstreamFacet earlier := order
  let precedes (F G : MaxChainFacet) := earlier (toUpstream F) (toUpstream G)
  refine ⟨Finite.of_injective toUpstream to_injective, hasFacet.map fromUpstream,
    ?_, precedes, ?_, ?_⟩
  · intro F
    simpa only [to_val] using facetSize (toUpstream F)
  · exact {
      irrefl := fun F => irrefl_of earlier (toUpstream F)
      trans := fun F G H hFG hGH =>
        IsTrans.trans (r := earlier) (toUpstream F) (toUpstream G) (toUpstream H) hFG hGH
      trichotomous := fun F G hFG hGF => to_injective
        (Std.Trichotomous.trichotomous (r := earlier) (toUpstream F) (toUpstream G) hFG hGF) }
  · intro F G hFG
    obtain ⟨H, hHG, z, hz, hnot, heq⟩ := ridge hFG
    refine ⟨fromUpstream H, ?_, z, ?_, ?_, ?_⟩
    · simpa only [precedes, to_from] using hHG
    · simpa only [to_val] using hz
    · simpa only [to_val] using hnot
    · simpa only [fromUpstream, to_val] using heq
