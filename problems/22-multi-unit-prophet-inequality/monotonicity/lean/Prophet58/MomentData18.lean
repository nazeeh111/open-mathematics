import Prophet58.MomentShape

namespace Prophet58.Moment.Jet

set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem piece78 : cover 4 0 11 32 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 4 0 11 32 (by decide +kernel)

theorem piece79 : cover 4 1 11 32 = true :=
  shape_ok (.node .leaf (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf)) 4 1 11 32 (by decide +kernel)

theorem piece80 : cover 4 2 10 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 2 10 32 (by decide +kernel)

theorem piece81 : cover 4 3 10 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 3 10 32 (by decide +kernel)

theorem piece82 : cover 4 2 11 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 2 11 32 (by decide +kernel)

end Prophet58.Moment.Jet
