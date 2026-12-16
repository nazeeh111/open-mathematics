import Prophet58.MomentShape

namespace Prophet58.Moment.Jet

set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem piece41 : cover 4 2 6 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 2 6 32 (by decide +kernel)

theorem piece42 : cover 4 3 6 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 3 6 32 (by decide +kernel)

theorem piece43 : cover 4 2 7 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 2 7 32 (by decide +kernel)

theorem piece44 : cover 4 3 7 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 3 7 32 (by decide +kernel)

end Prophet58.Moment.Jet
