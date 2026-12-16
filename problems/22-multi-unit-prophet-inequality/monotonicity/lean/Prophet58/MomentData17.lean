import Prophet58.MomentShape

namespace Prophet58.Moment.Jet

set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem piece73 : cover 4 3 8 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 3 8 32 (by decide +kernel)

theorem piece74 : cover 4 2 9 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 2 9 32 (by decide +kernel)

theorem piece75 : cover 4 3 9 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 3 9 32 (by decide +kernel)

theorem piece76 : cover 4 0 10 32 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 4 0 10 32 (by decide +kernel)

theorem piece77 : cover 4 1 10 32 = true :=
  shape_ok (.node .leaf (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf)) 4 1 10 32 (by decide +kernel)

end Prophet58.Moment.Jet
