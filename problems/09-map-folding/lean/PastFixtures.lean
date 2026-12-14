import PhysicalGrid
import OrderTactic

/-! These are direct tests of the original MapFolding.ValidStack
definition, with no order constraints added to the label strings. -/

namespace ThreeRows.Physical
open MapFolding

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000

def fixture0 : Assignment 6 := readLabels 6
  #[0,0,1,0,1,0,0,0,0,1,1,1,1,0,1,0,0,0,0,1,0,0,0,0,1,1,0]

theorem no_fixture0 : ¬ ∃ below, ValidStack fixture0 below := by
  apply no_stack (n := 6) (by decide) fixture0
  intro r h
  order_certificate h using ".proofs/fixture0.ord"

def fixture1 : Assignment 6 := readLabels 6
  #[1,0,1,1,1,0,1,1,0,0,0,1,0,1,0,1,1,1,0,1,0,0,0,1,1,0,0]

theorem no_fixture1 : ¬ ∃ below, ValidStack fixture1 below := by
  apply no_stack (n := 6) (by decide) fixture1
  intro r h
  order_certificate h using ".proofs/fixture1.ord"

def fixture2 : Assignment 5 := readLabels 5
  #[0,0,0,0,0,1,1,0,1,1,1,0,0,0,1,1,0,0,1,0,0,0]

theorem no_fixture2 : ¬ ∃ below, ValidStack fixture2 below := by
  apply no_stack (n := 5) (by decide) fixture2
  intro r h
  order_certificate h using ".proofs/fixture2.ord"

def fixture3 : Assignment 5 := readLabels 5
  #[0,1,1,1,1,1,0,0,1,1,0,0,1,1,1,0,1,1,1,1,0,1]

theorem no_fixture3 : ¬ ∃ below, ValidStack fixture3 below := by
  apply no_stack (n := 5) (by decide) fixture3
  intro r h
  order_certificate h using ".proofs/fixture3.ord"

def fixture5 : Assignment 6 := readLabels 6
  #[0,1,1,1,0,1,1,1,1,1,0,1,0,0,1,1,1,0,1,1,1,1,1,1,0,1,0]

theorem no_fixture5 : ¬ ∃ below, ValidStack fixture5 below := by
  apply no_stack (n := 6) (by decide) fixture5
  intro r h
  order_certificate h using ".proofs/fixture5.ord"

def fixture7 : Assignment 7 := readLabels 7
  #[1,1,0,0,1,1,0,1,1,1,1,1,0,1,0,0,1,0,0,1,0,0,1,1,1,1,1,
    0,1,1,1,0]

theorem no_fixture7 : ¬ ∃ below, ValidStack fixture7 below := by
  apply no_stack (n := 7) (by decide) fixture7
  intro r h
  order_certificate h using ".proofs/fixture7.ord"

def fixture9 : Assignment 8 := readLabels 8
  #[0,1,0,0,1,0,0,0,1,0,0,0,1,0,0,0,0,1,0,0,0,1,0,0,0,1,0,
    0,0,1,1,0,1,0,1,0,0]

theorem no_fixture9 : ¬ ∃ below, ValidStack fixture9 below := by
  apply no_stack (n := 8) (by decide) fixture9
  intro r h
  order_certificate h using ".proofs/fixture9.ord"

def fixture11 : Assignment 13 := readLabels 13
  #[1,0,0,0,1,0,0,1,0,1,1,0,1,0,0,1,1,0,0,0,0,1,0,1,1,0,1,
    1,0,1,0,1,0,0,1,0,0,1,0,0,1,0,0,0,0,1,0,1,0,1,0,0,0,1,
    0,1,1,0,1,1,0,1]

theorem no_fixture11 : ¬ ∃ below, ValidStack fixture11 below := by
  apply no_stack (n := 13) (by decide) fixture11
  intro r h
  order_certificate h using ".proofs/fixture11.ord"

end ThreeRows.Physical
