import Certified

open Boundary

namespace Eighteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def gates : Circuit := [
  (0,6), (1,7), (2,14), (3,15), (4,10), (5,11), (8,16), (9,17),
  (0,14), (1,15), (4,8), (5,9), (6,16), (7,17), (10,12), (11,13),
  (0,4), (1,5), (2,6), (3,7), (8,10), (9,11), (14,16), (15,17),
  (2,8), (3,9), (6,12), (7,13), (10,14), (11,15),
  (0,2), (1,3), (4,8), (5,9), (6,10), (7,11), (12,16), (13,17),
  (4,6), (5,7), (8,10), (9,11), (12,14), (13,15),
  (2,4), (3,5), (6,8), (7,9), (10,12), (11,13),
  (0,5), (1,14), (2,7), (3,16), (4,9), (6,11), (8,13), (10,15), (12,17),
  (1,6), (3,8), (5,10), (7,12), (9,14), (11,16),
  (2,5), (4,7), (6,9), (8,11), (10,13), (12,15), (14,17),
  (1,4), (3,6), (5,8), (7,10), (9,12), (11,14)]

theorem e229365 : Seen gates 262132 3 :=
  seen 229365 (by decide) (by decide) (by decide)

theorem e253943 : Seen gates 262133 2 :=
  seen 253943 (by decide) (by decide) (by decide)

theorem e249855 : Seen gates 262140 2 :=
  seen 249855 (by decide) (by decide) (by decide)

theorem e253951 : Seen gates 262141 1 :=
  seen 253951 (by decide) (by decide) (by decide)

def t0 : Probe gates :=
  probe 2 0 3 262132 262133 262140 262141
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    e229365 e253943 e249855 e253951

theorem e225269 : Seen gates 262128 4 :=
  seen 225269 (by decide) (by decide) (by decide)

theorem e245754 : Seen gates 262136 3 :=
  seen 245754 (by decide) (by decide) (by decide)

def t1 : Probe gates :=
  probe 3 2 3 262128 262132 262136 262140
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    e225269 e229365 e245754 e249855

theorem e237498 : Seen gates 262112 5 :=
  seen 237498 (by decide) (by decide) (by decide)

theorem e245690 : Seen gates 262120 4 :=
  seen 245690 (by decide) (by decide) (by decide)

def t2 : Probe gates :=
  probe 4 3 4 262112 262120 262128 262136
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    e237498 e245690 e225269 e245754

theorem e90368 : Seen gates 245760 14 :=
  seen 90368 (by decide) (by decide) (by decide)

theorem e90372 : Seen gates 249856 13 :=
  seen 90372 (by decide) (by decide) (by decide)

theorem e168456 : Seen gates 253952 13 :=
  seen 168456 (by decide) (by decide) (by decide)

theorem e114956 : Seen gates 258048 12 :=
  seen 114956 (by decide) (by decide) (by decide)

def t3 : Probe gates :=
  probe 13 12 13 245760 249856 253952 258048
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    e90368 e90372 e168456 e114956

theorem e36872 : Seen gates 229376 15 :=
  seen 36872 (by decide) (by decide) (by decide)

theorem e164360 : Seen gates 237568 14 :=
  seen 164360 (by decide) (by decide) (by decide)

def t4 : Probe gates :=
  probe 14 13 14 229376 237568 245760 253952
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    e36872 e164360 e90368 e168456

theorem e32776 : Seen gates 163840 16 :=
  seen 32776 (by decide) (by decide) (by decide)

theorem e164352 : Seen gates 172032 15 :=
  seen 164352 (by decide) (by decide) (by decide)

def t5 : Probe gates :=
  probe 15 13 16 163840 172032 229376 237568
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    e32776 e164352 e36872 e164360

theorem e225137 : Seen gates 262080 6 :=
  seen 225137 (by decide) (by decide) (by decide)

theorem e225141 : Seen gates 262096 5 :=
  seen 225141 (by decide) (by decide) (by decide)

def t6 : Probe gates :=
  probe 5 4 5 262080 262096 262112 262128
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    e225137 e225141 e237498 e225269

theorem e120157 : Seen gates 262016 7 :=
  seen 120157 (by decide) (by decide) (by decide)

theorem e248750 : Seen gates 262048 6 :=
  seen 248750 (by decide) (by decide) (by decide)

def t7 : Probe gates :=
  probe 6 5 6 262016 262048 262080 262112
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    e120157 e248750 e225137 e237498

theorem e235352 : Seen gates 261888 8 :=
  seen 235352 (by decide) (by decide) (by decide)

theorem e191150 : Seen gates 261952 7 :=
  seen 191150 (by decide) (by decide) (by decide)

def t8 : Probe gates :=
  probe 7 6 7 261888 261952 262016 262080
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    e235352 e191150 e120157 e225137

theorem e91477 : Seen gates 261632 9 :=
  seen 91477 (by decide) (by decide) (by decide)

theorem e95573 : Seen gates 261760 8 :=
  seen 95573 (by decide) (by decide) (by decide)

def t9 : Probe gates :=
  probe 8 7 8 261632 261760 261888 262016
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    e91477 e95573 e235352 e120157

theorem e235280 : Seen gates 261120 10 :=
  seen 235280 (by decide) (by decide) (by decide)

theorem e170666 : Seen gates 261376 9 :=
  seen 170666 (by decide) (by decide) (by decide)

def t10 : Probe gates :=
  probe 9 8 9 261120 261376 261632 261888
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    e235280 e170666 e91477 e235352

theorem e83281 : Seen gates 260096 11 :=
  seen 83281 (by decide) (by decide) (by decide)

theorem e83285 : Seen gates 260608 10 :=
  seen 83285 (by decide) (by decide) (by decide)

def t11 : Probe gates :=
  probe 10 9 10 260096 260608 261120 261632
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    e83281 e83285 e235280 e91477

theorem e166562 : Seen gates 259072 11 :=
  seen 166562 (by decide) (by decide) (by decide)

def t12 : Probe gates :=
  probe 11 10 11 258048 259072 260096 261120
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    e114956 e166562 e83281 e235280

theorem e145952 : Seen gates 256000 12 :=
  seen 145952 (by decide) (by decide) (by decide)

def t13 : Probe gates :=
  probe 12 11 12 253952 256000 258048 260096
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    e168456 e145952 e114956 e83281

theorem forward : Derivation gates (.yes 4) (.no 4) := by
  have r0 : Derivation gates (.yes 4) (.no 5) := Path.left 4
  have r1 : Derivation gates (.no 5) (.yes 6) := Path.cross (turn t6 (by decide)) t7 rfl (by decide)
  have r2 : Derivation gates (.yes 6) (.no 7) := Path.left 6
  have r3 : Derivation gates (.no 7) (.yes 8) := Path.cross (turn t8 (by decide)) t9 rfl (by decide)
  have r4 : Derivation gates (.yes 8) (.no 9) := Path.left 8
  have r5 : Derivation gates (.no 9) (.yes 10) := Path.cross (turn t10 (by decide)) t11 rfl (by decide)
  have r6 : Derivation gates (.yes 10) (.no 11) := Path.left 10
  have r7 : Derivation gates (.no 11) (.yes 12) := Path.cross (turn t12 (by decide)) t13 rfl (by decide)
  have r8 : Derivation gates (.yes 12) (.no 13) := Path.left 12
  have r9 : Derivation gates (.no 13) (.yes 14) := Path.cross (turn t3 (by decide)) t4 rfl (by decide)
  have r10 : Derivation gates (.yes 14) (.no 15) := Path.left 14
  have r11 : Derivation gates (.no 15) (.yes 13) := Path.cross t5 (turn t3 (by decide)) rfl (by decide)
  have r12 : Derivation gates (.yes 13) (.no 12) := Path.right 12
  have r13 : Derivation gates (.no 12) (.yes 11) := Path.cross t13 (turn t12 (by decide)) rfl (by decide)
  have r14 : Derivation gates (.yes 11) (.no 10) := Path.right 10
  have r15 : Derivation gates (.no 10) (.yes 9) := Path.cross t11 (turn t10 (by decide)) rfl (by decide)
  have r16 : Derivation gates (.yes 9) (.no 8) := Path.right 8
  have r17 : Derivation gates (.no 8) (.yes 7) := Path.cross t9 (turn t8 (by decide)) rfl (by decide)
  have r18 : Derivation gates (.yes 7) (.no 6) := Path.right 6
  have r19 : Derivation gates (.no 6) (.yes 5) := Path.cross t7 (turn t6 (by decide)) rfl (by decide)
  have r20 : Derivation gates (.yes 5) (.no 4) := Path.right 4
  exact (Path.trans (Path.trans (Path.trans (Path.trans (Path.trans (Path.trans (Path.trans (Path.trans (Path.trans (Path.trans (Path.trans (Path.trans (Path.trans (Path.trans (Path.trans (Path.trans (Path.trans (Path.trans (Path.trans (Path.trans r0 r1) r2) r3) r4) r5) r6) r7) r8) r9) r10) r11) r12) r13) r14) r15) r16) r17) r18) r19) r20)

theorem backward : Derivation gates (.no 4) (.yes 4) := by
  have r0 : Derivation gates (.no 4) (.yes 2) := Path.cross t2 (turn t0 (by decide)) rfl (by decide)
  have r1 : Derivation gates (.yes 2) (.no 3) := Path.left 2
  have r2 : Derivation gates (.no 3) (.yes 4) := Path.cross (turn t1 (by decide)) t2 rfl (by decide)
  exact (Path.trans (Path.trans r0 r1) r2)

theorem impossible (M N : Layer 18) : ¬ completes gates M N :=
  closed 4 forward backward M N

end Eighteen

#print axioms Eighteen.impossible
