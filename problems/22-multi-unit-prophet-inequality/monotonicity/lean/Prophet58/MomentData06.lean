import Prophet58.MomentShape

namespace Prophet58.Moment.Jet

set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem piece26 : cover 4 4 3 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 4 3 32 (by decide +kernel)

theorem piece27 : cover 4 5 3 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 5 3 32 (by decide +kernel)

theorem piece28 : cover 4 6 2 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf) .leaf) 4 6 2 32 (by decide +kernel)

theorem piece29 : cover 4 7 2 32 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 4 7 2 32 (by decide +kernel)

theorem piece30 : cover 4 6 3 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 6 3 32 (by decide +kernel)

end Prophet58.Moment.Jet
