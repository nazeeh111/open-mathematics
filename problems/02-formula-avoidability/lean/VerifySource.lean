import Checks.Source0000
import Checks.Source0048
import Checks.Source0096
import Checks.Source0192
import Checks.Source0288
import Checks.Source0384
import Checks.Source0480
import Checks.Source0576
import Checks.Source0672
import Checks.Source0768
import Checks.Source0864
import Checks.Source0960
import Checks.Source1056
import Checks.Source1152
import Checks.Source1248
import Checks.Source1344
import Checks.Source1440
import Checks.Source1536
import Checks.Source1632
import Checks.Source1728
import Checks.Source1824
import Checks.Source1920
import Checks.Source2016
import Checks.Source2112
import Checks.Source2208
import Checks.Source2304
import Checks.Source2400
import Checks.Source2496
import Checks.Source2592
import Checks.Source2688
import Checks.Source2784

namespace FormulaAvoidability.B5.Marked

theorem source_checked : Checked sourceTest 0 2873 :=
  (joinExact sourceTest 0 1344 1344 1529 2873 rfl rfl
    (joinExact sourceTest 0 576 576 768 1344 rfl rfl
    (joinExact sourceTest 0 192 192 384 576 rfl rfl
    (joinExact sourceTest 0 48 48 144 192 rfl rfl
    Source0000
    (joinExact sourceTest 48 48 96 96 144 rfl rfl
    Source0048
    Source0096))
    (joinExact sourceTest 192 192 384 192 384 rfl rfl
    (joinExact sourceTest 192 96 288 96 192 rfl rfl
    Source0192
    Source0288)
    (joinExact sourceTest 384 96 480 96 192 rfl rfl
    Source0384
    Source0480)))
    (joinExact sourceTest 576 384 960 384 768 rfl rfl
    (joinExact sourceTest 576 192 768 192 384 rfl rfl
    (joinExact sourceTest 576 96 672 96 192 rfl rfl
    Source0576
    Source0672)
    (joinExact sourceTest 768 96 864 96 192 rfl rfl
    Source0768
    Source0864))
    (joinExact sourceTest 960 192 1152 192 384 rfl rfl
    (joinExact sourceTest 960 96 1056 96 192 rfl rfl
    Source0960
    Source1056)
    (joinExact sourceTest 1152 96 1248 96 192 rfl rfl
    Source1152
    Source1248))))
    (joinExact sourceTest 1344 768 2112 761 1529 rfl rfl
    (joinExact sourceTest 1344 384 1728 384 768 rfl rfl
    (joinExact sourceTest 1344 192 1536 192 384 rfl rfl
    (joinExact sourceTest 1344 96 1440 96 192 rfl rfl
    Source1344
    Source1440)
    (joinExact sourceTest 1536 96 1632 96 192 rfl rfl
    Source1536
    Source1632))
    (joinExact sourceTest 1728 192 1920 192 384 rfl rfl
    (joinExact sourceTest 1728 96 1824 96 192 rfl rfl
    Source1728
    Source1824)
    (joinExact sourceTest 1920 96 2016 96 192 rfl rfl
    Source1920
    Source2016)))
    (joinExact sourceTest 2112 384 2496 377 761 rfl rfl
    (joinExact sourceTest 2112 192 2304 192 384 rfl rfl
    (joinExact sourceTest 2112 96 2208 96 192 rfl rfl
    Source2112
    Source2208)
    (joinExact sourceTest 2304 96 2400 96 192 rfl rfl
    Source2304
    Source2400))
    (joinExact sourceTest 2496 192 2688 185 377 rfl rfl
    (joinExact sourceTest 2496 96 2592 96 192 rfl rfl
    Source2496
    Source2592)
    (joinExact sourceTest 2688 96 2784 89 185 rfl rfl
    Source2688
    Source2784)))))

#print axioms source_checked

end FormulaAvoidability.B5.Marked
