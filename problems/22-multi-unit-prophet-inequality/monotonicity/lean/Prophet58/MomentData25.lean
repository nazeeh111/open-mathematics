import Prophet58.MomentShape

namespace Prophet58.Moment.Jet

set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem piece110 : cover 4 2 12 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 2 12 32 (by decide +kernel)

theorem piece111 : cover 3 6 24 64 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 3 6 24 64 (by decide +kernel)

theorem piece112 : cover 3 7 24 64 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 3 7 24 64 (by decide +kernel)

theorem piece113 : cover 3 6 25 64 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 3 6 25 64 (by decide +kernel)

theorem piece114 : cover 3 7 25 64 = true :=
  shape_ok (.node .leaf (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 3 7 25 64 (by decide +kernel)

theorem piece115 : cover 4 2 13 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 2 13 32 (by decide +kernel)

theorem piece116 : cover 3 6 26 64 = true :=
  shape_ok (.node .leaf .leaf .leaf (.node .leaf .leaf .leaf .leaf)) 3 6 26 64 (by decide +kernel)

end Prophet58.Moment.Jet
