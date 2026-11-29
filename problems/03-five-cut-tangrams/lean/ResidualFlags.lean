import Lean

namespace Tangrams.Exceptional

def positions_0_1 : List (Nat × Nat) := [(133, 20), (147, 16), (148, 24), (151, 16), (152, 16), (198, 22), (199, 22), (209, 18)]
def positions_0_9 : List (Nat × Nat) := [(255, 24)]

def row_0 (b : Fin 17) : List (Nat × Nat) :=
  if b = 1 then positions_0_1 else
  if b = 9 then positions_0_9 else
  []

def positions_1_2 : List (Nat × Nat) := [(8, 18), (13, 26), (14, 24), (67, 24), (117, 20), (130, 18), (134, 16), (242, 34), (243, 34), (245, 26)]
def positions_1_4 : List (Nat × Nat) := [(252, 30), (253, 28)]
def positions_1_6 : List (Nat × Nat) := [(252, 20), (255, 18)]
def positions_1_7 : List (Nat × Nat) := [(254, 20)]

def row_1 (b : Fin 17) : List (Nat × Nat) :=
  if b = 2 then positions_1_2 else
  if b = 4 then positions_1_4 else
  if b = 6 then positions_1_6 else
  if b = 7 then positions_1_7 else
  []

def positions_2_3 : List (Nat × Nat) := [(80, 18), (114, 20), (121, 18), (187, 22), (188, 22)]
def positions_2_6 : List (Nat × Nat) := [(255, 16)]

def row_2 (b : Fin 17) : List (Nat × Nat) :=
  if b = 3 then positions_2_3 else
  if b = 6 then positions_2_6 else
  []

def positions_3_4 : List (Nat × Nat) := [(58, 20), (94, 20), (95, 18), (155, 16), (161, 18), (173, 18), (174, 18)]
def positions_3_6 : List (Nat × Nat) := [(255, 16)]

def row_3 (b : Fin 17) : List (Nat × Nat) :=
  if b = 4 then positions_3_4 else
  if b = 6 then positions_3_6 else
  []

def positions_4_5 : List (Nat × Nat) := [(1, 28), (2, 28), (11, 24), (12, 24), (102, 16), (120, 20), (129, 18), (130, 18)]
def positions_4_6 : List (Nat × Nat) := [(255, 16)]

def row_4 (b : Fin 17) : List (Nat × Nat) :=
  if b = 5 then positions_4_5 else
  if b = 6 then positions_4_6 else
  []

def positions_5_6 : List (Nat × Nat) := [(10, 20), (44, 20), (73, 16), (74, 16), (78, 18), (79, 18), (120, 18), (121, 16), (136, 20), (160, 22), (161, 20), (198, 16), (201, 24), (255, 16)]

def row_5 (b : Fin 17) : List (Nat × Nat) :=
  if b = 6 then positions_5_6 else
  []

def positions_6_7 : List (Nat × Nat) := [(7, 16), (32, 18), (61, 16), (62, 16), (64, 20), (86, 22), (89, 22), (90, 22), (152, 16), (153, 16), (212, 16)]

def row_6 (b : Fin 17) : List (Nat × Nat) :=
  if b = 7 then positions_6_7 else
  []

def positions_7_6 : List (Nat × Nat) := [(255, 16)]
def positions_7_8 : List (Nat × Nat) := [(4, 18), (24, 20), (25, 20), (89, 22), (97, 20), (98, 20), (130, 20), (144, 20), (165, 18), (179, 16), (183, 16), (185, 18), (186, 18), (207, 16), (208, 16), (230, 22), (231, 22)]

def row_7 (b : Fin 17) : List (Nat × Nat) :=
  if b = 6 then positions_7_6 else
  if b = 8 then positions_7_8 else
  []

def positions_8_6 : List (Nat × Nat) := [(255, 16)]
def positions_8_9 : List (Nat × Nat) := [(7, 20), (59, 18), (60, 18), (67, 24), (69, 24), (72, 20), (110, 16), (111, 16), (132, 16), (133, 16), (134, 18), (135, 20), (142, 20), (216, 16), (217, 16), (227, 20)]

def row_8 (b : Fin 17) : List (Nat × Nat) :=
  if b = 6 then positions_8_6 else
  if b = 9 then positions_8_9 else
  []

def positions_9_0 : List (Nat × Nat) := [(241, 18)]
def positions_9_1 : List (Nat × Nat) := [(241, 18)]
def positions_9_2 : List (Nat × Nat) := [(241, 18)]
def positions_9_3 : List (Nat × Nat) := [(241, 18)]
def positions_9_4 : List (Nat × Nat) := [(241, 18)]
def positions_9_5 : List (Nat × Nat) := [(241, 18)]
def positions_9_6 : List (Nat × Nat) := [(241, 18), (255, 18)]
def positions_9_7 : List (Nat × Nat) := [(241, 18), (254, 20)]
def positions_9_8 : List (Nat × Nat) := [(241, 18)]
def positions_9_10 : List (Nat × Nat) := [(1, 20), (35, 20), (47, 20), (106, 18), (166, 20), (167, 22), (168, 22), (169, 22), (194, 24), (241, 18)]
def positions_9_11 : List (Nat × Nat) := [(241, 18)]
def positions_9_12 : List (Nat × Nat) := [(241, 18)]
def positions_9_13 : List (Nat × Nat) := [(241, 18)]
def positions_9_14 : List (Nat × Nat) := [(241, 18)]
def positions_9_15 : List (Nat × Nat) := [(241, 18)]
def positions_9_16 : List (Nat × Nat) := [(241, 18)]

def row_9 (b : Fin 17) : List (Nat × Nat) :=
  if b = 0 then positions_9_0 else
  if b = 1 then positions_9_1 else
  if b = 2 then positions_9_2 else
  if b = 3 then positions_9_3 else
  if b = 4 then positions_9_4 else
  if b = 5 then positions_9_5 else
  if b = 6 then positions_9_6 else
  if b = 7 then positions_9_7 else
  if b = 8 then positions_9_8 else
  if b = 10 then positions_9_10 else
  if b = 11 then positions_9_11 else
  if b = 12 then positions_9_12 else
  if b = 13 then positions_9_13 else
  if b = 14 then positions_9_14 else
  if b = 15 then positions_9_15 else
  if b = 16 then positions_9_16 else
  []

def positions_10_6 : List (Nat × Nat) := [(255, 16)]
def positions_10_11 : List (Nat × Nat) := [(202, 18), (211, 24)]

def row_10 (b : Fin 17) : List (Nat × Nat) :=
  if b = 6 then positions_10_6 else
  if b = 11 then positions_10_11 else
  []

def positions_11_0 : List (Nat × Nat) := [(247, 16), (248, 16)]
def positions_11_1 : List (Nat × Nat) := [(247, 16), (248, 16)]
def positions_11_2 : List (Nat × Nat) := [(247, 16), (248, 16)]
def positions_11_3 : List (Nat × Nat) := [(247, 16), (248, 16)]
def positions_11_4 : List (Nat × Nat) := [(247, 16), (248, 16), (253, 18)]
def positions_11_5 : List (Nat × Nat) := [(247, 16), (248, 16)]
def positions_11_6 : List (Nat × Nat) := [(247, 16), (248, 16), (255, 16)]
def positions_11_7 : List (Nat × Nat) := [(247, 16), (248, 16)]
def positions_11_8 : List (Nat × Nat) := [(247, 16), (248, 16)]
def positions_11_9 : List (Nat × Nat) := [(247, 16), (248, 16)]
def positions_11_10 : List (Nat × Nat) := [(247, 16), (248, 16)]
def positions_11_12 : List (Nat × Nat) := [(97, 18), (126, 20), (127, 20), (128, 20), (129, 22), (139, 16), (140, 16), (141, 16), (160, 18), (161, 16), (165, 16), (178, 22), (182, 20), (183, 20), (186, 18), (187, 18), (211, 18), (247, 16), (248, 16)]
def positions_11_13 : List (Nat × Nat) := [(247, 16), (248, 16)]
def positions_11_14 : List (Nat × Nat) := [(247, 16), (248, 16)]
def positions_11_15 : List (Nat × Nat) := [(247, 16), (248, 16)]
def positions_11_16 : List (Nat × Nat) := [(247, 16), (248, 16)]

def row_11 (b : Fin 17) : List (Nat × Nat) :=
  if b = 0 then positions_11_0 else
  if b = 1 then positions_11_1 else
  if b = 2 then positions_11_2 else
  if b = 3 then positions_11_3 else
  if b = 4 then positions_11_4 else
  if b = 5 then positions_11_5 else
  if b = 6 then positions_11_6 else
  if b = 7 then positions_11_7 else
  if b = 8 then positions_11_8 else
  if b = 9 then positions_11_9 else
  if b = 10 then positions_11_10 else
  if b = 12 then positions_11_12 else
  if b = 13 then positions_11_13 else
  if b = 14 then positions_11_14 else
  if b = 15 then positions_11_15 else
  if b = 16 then positions_11_16 else
  []

def positions_12_6 : List (Nat × Nat) := [(255, 16)]
def positions_12_13 : List (Nat × Nat) := [(14, 24), (15, 22), (92, 16), (106, 16), (149, 18), (178, 18), (223, 22)]

def row_12 (b : Fin 17) : List (Nat × Nat) :=
  if b = 6 then positions_12_6 else
  if b = 13 then positions_12_13 else
  []

def positions_13_6 : List (Nat × Nat) := [(254, 24), (255, 18)]
def positions_13_14 : List (Nat × Nat) := [(10, 16), (13, 20), (14, 20), (38, 16), (130, 18), (183, 22), (186, 22), (194, 18), (214, 18)]

def row_13 (b : Fin 17) : List (Nat × Nat) :=
  if b = 6 then positions_13_6 else
  if b = 14 then positions_13_14 else
  []

def positions_14_6 : List (Nat × Nat) := [(254, 24), (255, 18)]
def positions_14_9 : List (Nat × Nat) := [(253, 28)]
def positions_14_15 : List (Nat × Nat) := [(70, 22), (142, 18), (144, 22), (204, 24), (227, 20), (229, 20), (230, 20), (231, 20)]

def row_14 (b : Fin 17) : List (Nat × Nat) :=
  if b = 6 then positions_14_6 else
  if b = 9 then positions_14_9 else
  if b = 15 then positions_14_15 else
  []

def positions_15_2 : List (Nat × Nat) := [(248, 18)]
def positions_15_6 : List (Nat × Nat) := [(255, 16)]
def positions_15_10 : List (Nat × Nat) := [(248, 18)]
def positions_15_14 : List (Nat × Nat) := [(248, 18)]
def positions_15_16 : List (Nat × Nat) := [(31, 16), (44, 20), (45, 18)]

def row_15 (b : Fin 17) : List (Nat × Nat) :=
  if b = 2 then positions_15_2 else
  if b = 6 then positions_15_6 else
  if b = 10 then positions_15_10 else
  if b = 14 then positions_15_14 else
  if b = 16 then positions_15_16 else
  []

def positions_16_0 : List (Nat × Nat) := [(25, 16), (45, 24), (46, 24), (47, 24), (50, 22), (51, 22), (68, 20), (75, 16), (77, 16), (132, 18), (183, 18), (197, 16), (249, 18), (250, 18)]
def positions_16_6 : List (Nat × Nat) := [(255, 16)]
def positions_16_11 : List (Nat × Nat) := [(249, 18)]

def row_16 (b : Fin 17) : List (Nat × Nat) :=
  if b = 0 then positions_16_0 else
  if b = 6 then positions_16_6 else
  if b = 11 then positions_16_11 else
  []

def positions (a b : Fin 17) : List (Nat × Nat) :=
  if a = 0 then row_0 b else
  if a = 1 then row_1 b else
  if a = 2 then row_2 b else
  if a = 3 then row_3 b else
  if a = 4 then row_4 b else
  if a = 5 then row_5 b else
  if a = 6 then row_6 b else
  if a = 7 then row_7 b else
  if a = 8 then row_8 b else
  if a = 9 then row_9 b else
  if a = 10 then row_10 b else
  if a = 11 then row_11 b else
  if a = 12 then row_12 b else
  if a = 13 then row_13 b else
  if a = 14 then row_14 b else
  if a = 15 then row_15 b else
  if a = 16 then row_16 b else
  []

def flag (a b : Fin 17) (s n : Nat) : Bool := (positions a b).contains (s, n)

end Tangrams.Exceptional
