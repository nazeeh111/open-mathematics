import Certified

open Boundary

namespace Marked

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def gates : Circuit := [
  (0,17), (1,16), (2,3), (4,5), (6,7), (8,9), (10,11), (12,13), (14,15),
  (0,2), (3,17), (4,6), (5,7), (8,10), (9,11), (12,14), (13,15),
  (0,4), (7,17), (8,12), (11,15),
  (1,15), (2,10), (3,11), (4,14), (5,13), (6,12), (7,9), (8,16),
  (0,8), (1,17), (2,5), (3,7), (4,6), (9,11), (10,13), (12,14), (15,16),
  (2,3), (5,10), (6,9), (7,12), (13,14),
  (3,4), (5,12), (7,10), (11,13),
  (2,3), (4,7), (5,6), (9,10), (11,12), (13,14),
  (3,4), (6,7), (9,11), (12,13),
  (4,5), (6,9), (7,11), (10,12),
  (3,4), (5,6), (7,9), (10,11), (12,13),
  (0,14), (2,16),
  (1,14), (2,15),
  (0,13), (2,17), (3,16), (8,14),
  (1,13), (2,8), (3,15), (14,17),
  (0,12), (1,2), (3,14), (4,16), (8,13), (15,17),
  (0,1), (2,12), (3,8), (4,15), (13,14), (16,17),
  (1,11), (2,3), (4,13), (5,16), (8,12), (14,15),
  (1,2), (3,11), (4,8), (5,14), (12,13), (15,16),
  (2,10), (3,4), (5,12), (6,15), (8,11), (13,14),
  (2,3), (4,10), (5,8), (6,13), (11,12), (14,15),
  (3,9), (4,5), (6,11), (7,14), (8,10), (12,13),
  (3,4), (5,9), (6,8), (7,12), (10,11), (13,14),
  (5,6), (7,10), (8,9), (11,12),
  (4,5), (7,8), (9,10), (12,13),
  (6,7), (10,11),
  (5,6), (11,12)]

theorem e248458 : Seen gates 261632 9 :=
  seen 248458 (by decide) (by decide) (by decide)

theorem e240803 : Seen gates 261760 8 :=
  seen 240803 (by decide) (by decide) (by decide)

theorem e175788 : Seen gates 261888 8 :=
  seen 175788 (by decide) (by decide) (by decide)

theorem e241315 : Seen gates 262016 7 :=
  seen 241315 (by decide) (by decide) (by decide)

def t0 : Probe gates :=
  probe 8 7 8 261632 261760 261888 262016
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    e248458 e240803 e175788 e241315

theorem e232074 : Seen gates 261120 10 :=
  seen 232074 (by decide) (by decide) (by decide)

theorem e130816 : Seen gates 261376 9 :=
  seen 130816 (by decide) (by decide) (by decide)

def t1 : Probe gates :=
  probe 9 8 9 261120 261376 261632 261888
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    e232074 e130816 e248458 e175788

theorem e175265 : Seen gates 260608 10 :=
  seen 175265 (by decide) (by decide) (by decide)

theorem e164093 : Seen gates 260864 9 :=
  seen 164093 (by decide) (by decide) (by decide)

def t2 : Probe gates :=
  probe 9 8 10 260608 260864 261632 261888
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    e175265 e164093 e248458 e175788

theorem e131324 : Seen gates 258560 11 :=
  seen 131324 (by decide) (by decide) (by decide)

theorem e131325 : Seen gates 258816 10 :=
  seen 131325 (by decide) (by decide) (by decide)

def t3 : Probe gates :=
  probe 10 8 11 258560 258816 260608 260864
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    e131324 e131325 e175265 e164093

theorem forward : Derivation gates (.yes 9) (.no 9) := by
  have r0 : Derivation gates (.yes 9) (.no 8) := Path.right 8
  have r1 : Derivation gates (.no 8) (.yes 10) := Path.cross (turn t0 (by decide)) t3 rfl (by decide)
  have r2 : Derivation gates (.yes 10) (.no 9) := Path.right 9
  exact (Path.trans (Path.trans r0 r1) r2)

theorem backward : Derivation gates (.no 9) (.yes 9) := by
  have r0 : Derivation gates (.no 9) (.yes 9) := Path.cross t2 t1 rfl (by decide)
  exact r0

theorem impossible (M N : Layer 18) : ¬ completes gates M N :=
  closed 9 forward backward M N

end Marked

#print axioms Marked.impossible
