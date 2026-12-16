import Prophet58.MomentShape

namespace Prophet58.Moment.Jet

set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem piece142 : cover 3 8 26 64 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 3 8 26 64 (by decide +kernel)

theorem piece143 : cover 3 9 26 64 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 3 9 26 64 (by decide +kernel)

theorem piece144 : cover 2 16 54 128 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 2 16 54 128 (by decide +kernel)

theorem piece145 : cover 2 17 54 128 = true :=
  shape_ok (.node .leaf .leaf .leaf (.node .leaf .leaf .leaf .leaf)) 2 17 54 128 (by decide +kernel)

theorem piece146 : cover 2 16 55 128 = true :=
  shape_ok (.node .leaf .leaf .leaf (.node .leaf .leaf .leaf .leaf)) 2 16 55 128 (by decide +kernel)

end Prophet58.Moment.Jet
