module
public import Publication9.Colourings

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal

namespace Publication9
instance : IsProbabilityMeasure colouringMeasure := by
  constructor
  simp [colouringMeasure]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
namespace ColourResponse
variable {K : Set X}

/-- The averaging response takes values in a convex K, without closedness. -/
theorem integral_rep_mem (hK : Convex ℝ K) (F : Colouring K) :
    (∫ t, Colouring.rep F t ∂colouringMeasure) ∈ K := by
  let f := Colouring.rep F
  have hh := (convex_convexHull ℝ (range f)).average_mem
    ((f.finite_range.isCompact_convexHull ℝ).isClosed)
    (Eventually.of_forall (fun t => subset_convexHull ℝ _ (mem_range_self t)))
    (f.integrable_of_isFiniteMeasure (μ := colouringMeasure))
  have hs : range f ⊆ K := by
    rintro x ⟨t, rfl⟩
    exact Colouring.rep_mem F t
  simpa only [average_eq_integral] using (convexHull_min hs hK) hh

/-- Main.tex P₀(H)=∫H. -/
def averaging (hK : Convex ℝ K) : ColourResponse K where
  toFun F := ⟨∫ t, Colouring.rep F t ∂colouringMeasure, integral_rep_mem hK F⟩
  nonexpansive := by
    apply LipschitzWith.of_dist_le_mul
    intro F G
    simp only [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm]
    rw [← integral_sub (Colouring.rep F).integrable_of_isFiniteMeasure
      (Colouring.rep G).integrable_of_isFiniteMeasure]
    exact (norm_integral_le_integral_norm _).trans_eq (by
      simpa only [Subtype.dist_eq, dist_eq_norm] using (Colouring.dist_rep F G).symm)

/-- The formula does not depend on the chosen simple representative. -/
theorem averaging_ofSimple (hK : Convex ℝ K) (f : MeasureTheory.SimpleFunc ℝ X)
    (hf : IntervalStep f) (hm : ∀ t, f t ∈ K) :
    ((averaging hK).toFun (Colouring.ofSimple f hf hm)).val = ∫ t, f t ∂colouringMeasure := by
  apply integral_congr_ae
  exact (Integrable.toL1_eq_toL1_iff _ _
    (Colouring.rep (Colouring.ofSimple f hf hm)).integrable_of_isFiniteMeasure
    f.integrable_of_isFiniteMeasure).mp (Colouring.rep_L1 (Colouring.ofSimple f hf hm))

/-- The diagonal of the initial averaging response is the identity. -/
@[simp] theorem averaging_const (hK : Convex ℝ K) (y : K) :
    (averaging hK).toFun (Colouring.const y) = y := by
  apply Subtype.ext
  have h := averaging_ofSimple hK (SimpleFunc.const ℝ y.val) (.const y.val) (fun _ => y.property)
  change ((averaging hK).toFun (Colouring.const y)).val = (∫ _ : ℝ, y.val ∂colouringMeasure) at h
  simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using h

end ColourResponse
end Publication9
