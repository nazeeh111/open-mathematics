import Prophet58.MomentShape

namespace Prophet58.Moment.Jet

set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem piece105 : cover 4 7 11 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 7 11 32 (by decide +kernel)

theorem piece106 : cover 4 0 12 32 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 4 0 12 32 (by decide +kernel)

theorem piece107 : cover 4 1 12 32 = true :=
  shape_ok (.node .leaf (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 1 12 32 (by decide +kernel)

theorem piece108 : cover 4 0 13 32 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 4 0 13 32 (by decide +kernel)

theorem piece109 : cover 4 1 13 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 1 13 32 (by decide +kernel)

end Prophet58.Moment.Jet
