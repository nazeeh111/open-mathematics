import Prophet58.MomentShape

namespace Prophet58.Moment.Jet

set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem piece185 : cover 6 2 3 8 = true :=
  shape_ok (.node (.node (.node (.node .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf .leaf) 6 2 3 8 (by decide +kernel)

theorem piece186 : cover 6 3 3 8 = true :=
  shape_ok .leaf 6 3 3 8 (by decide +kernel)

end Prophet58.Moment.Jet
