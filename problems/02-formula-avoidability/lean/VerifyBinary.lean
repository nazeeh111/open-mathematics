import Checks.Binary0000
import Checks.Binary0004
import Checks.Binary0016
import Checks.Binary0032
import Checks.Binary0048
import Checks.Binary0064
import Checks.Binary0065
import Checks.Binary0066
import Checks.Binary0067
import Checks.Binary0072
import Checks.Binary0073
import Checks.Binary0074
import Checks.Binary0075
import Checks.Binary0080
import Checks.Binary0082
import Checks.Binary0084
import Checks.Binary0086
import Checks.Binary0088
import Checks.Binary0090
import Checks.Binary0092
import Checks.Binary0094
import Checks.Binary0095

namespace FormulaAvoidability.B5.Marked

theorem binary_checked : Checked flatInitial 0 96 :=
  (joinExact flatInitial 0 74 74 22 96 rfl rfl
    (joinExact flatInitial 0 64 64 10 74 rfl rfl
    (joinExact flatInitial 0 16 16 48 64 rfl rfl
    (joinExact flatInitial 0 4 4 12 16 rfl rfl
    Binary0000
    Binary0004)
    (joinExact flatInitial 16 16 32 32 48 rfl rfl
    Binary0016
    (joinExact flatInitial 32 16 48 16 32 rfl rfl
    Binary0032
    Binary0048)))
    (joinExact flatInitial 64 3 67 7 10 rfl rfl
    (joinExact flatInitial 64 1 65 2 3 rfl rfl
    Binary0064
    (joinExact flatInitial 65 1 66 1 2 rfl rfl
    Binary0065
    Binary0066))
    (joinExact flatInitial 67 5 72 2 7 rfl rfl
    Binary0067
    (joinExact flatInitial 72 1 73 1 2 rfl rfl
    Binary0072
    Binary0073))))
    (joinExact flatInitial 74 12 86 10 22 rfl rfl
    (joinExact flatInitial 74 6 80 6 12 rfl rfl
    (joinExact flatInitial 74 1 75 5 6 rfl rfl
    Binary0074
    Binary0075)
    (joinExact flatInitial 80 2 82 4 6 rfl rfl
    Binary0080
    (joinExact flatInitial 82 2 84 2 4 rfl rfl
    Binary0082
    Binary0084)))
    (joinExact flatInitial 86 6 92 4 10 rfl rfl
    (joinExact flatInitial 86 2 88 4 6 rfl rfl
    Binary0086
    (joinExact flatInitial 88 2 90 2 4 rfl rfl
    Binary0088
    Binary0090))
    (joinExact flatInitial 92 2 94 2 4 rfl rfl
    Binary0092
    (joinExact flatInitial 94 1 95 1 2 rfl rfl
    Binary0094
    Binary0095)))))

#print axioms binary_checked

end FormulaAvoidability.B5.Marked
