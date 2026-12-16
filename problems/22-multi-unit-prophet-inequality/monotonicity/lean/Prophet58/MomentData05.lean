import Prophet58.MomentShape

namespace Prophet58.Moment.Jet

set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem piece20 : cover 4 6 0 32 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 4 6 0 32 (by decide +kernel)

theorem piece21 : cover 4 7 0 32 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 4 7 0 32 (by decide +kernel)

theorem piece22 : cover 4 6 1 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf) .leaf) 4 6 1 32 (by decide +kernel)

theorem piece23 : cover 4 7 1 32 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 4 7 1 32 (by decide +kernel)

theorem piece24 : cover 4 4 2 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 4 2 32 (by decide +kernel)

theorem piece25 : cover 4 5 2 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 5 2 32 (by decide +kernel)

end Prophet58.Moment.Jet
