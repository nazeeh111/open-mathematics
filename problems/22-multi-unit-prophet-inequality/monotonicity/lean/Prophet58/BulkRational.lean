import Prophet58.BulkProfile
import Prophet58.BulkData
import Prophet58.BulkJensen

/-! A second construction using only a sequence of positive
quadratic coefficients verified by integer arithmetic. -/
namespace Prophet58.Bulk
noncomputable section

theorem rational_profile : Profile (score data) where
  range := score_range passed
  curve := fun hp hb hx hy he => quadratic passed hp hb hx hy he

end
end Prophet58.Bulk
