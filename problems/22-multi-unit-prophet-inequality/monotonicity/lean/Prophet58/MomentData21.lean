import Prophet58.MomentShape

namespace Prophet58.Moment.Jet

set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem piece91 : cover 4 7 9 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 7 9 32 (by decide +kernel)

theorem piece92 : cover 4 4 10 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 4 10 32 (by decide +kernel)

theorem piece93 : cover 4 5 10 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 5 10 32 (by decide +kernel)

theorem piece94 : cover 3 8 22 64 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 3 8 22 64 (by decide +kernel)

theorem piece95 : cover 3 9 22 64 = true :=
  shape_ok (.node .leaf .leaf .leaf (.node .leaf .leaf .leaf .leaf)) 3 9 22 64 (by decide +kernel)

end Prophet58.Moment.Jet
