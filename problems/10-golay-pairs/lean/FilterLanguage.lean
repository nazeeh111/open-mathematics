import QuarticBlock

namespace FilterLanguage
open QuarticBlock

/-- Digits 1 through 4 represent (--), (-+), (+-), (++); digit zero
represents the pair (0,0) outside the finite binary word. -/
abbrev Letter := Fin 4
def digit (a : Letter) := a.val+1
def signs (d : Nat) : Int × Int := if d=0 then (0,0) else
  (if d≤2 then -1 else 1, if d%2=1 then -1 else 1)
def letter (p : Int × Int) : Letter :=
  ⟨(if p.1 < 0 then 0 else 2) + (if p.2 < 0 then 0 else 1), by split <;> split <;> decide⟩

def allLetters : List Letter := [0,1,2,3]
private theorem inLetters : ∀ a : Letter, a ∈ allLetters := by decide

def block (c : Code) (b : Letter) : List Letter :=
  let a := signs (digit b)
  (List.range 10).map fun i => letter (combine a.1 a.2 (c.u i) (c.v i))

/-- tap k uses the coefficient w_(4-k) for A and -root*w_k for B. -/
def tap (c : Code) (k d : Nat) : Int :=
  Int.ofNat (c.filter[4-k]?.getD 0) * (signs d).1 -
    (c.root : Int) * Int.ofNat (c.filter[k]?.getD 0) * (signs d).2

def back (p : List Nat) (i : Nat) := p[i]?.getD 0

def coefficient (c : Code) (p : List Nat) (d : Nat) : Int :=
  tap c 0 d + tap c 1 (back p 0) + tap c 2 (back p 1) +
  tap c 3 (back p 2) + tap c 4 (back p 3)

def pads : List Nat := [0,0,0,0]

/-- Every coefficient of A W* - root B W is zero modulo 5.
Splitting at the current digit visits exactly degrees 0,...,length+3.
The past is in reverse order; missing left entries are zero. -/
def modular (c : Code) (w : List Letter) : Prop :=
  ∀ (past : List Nat) (d : Nat) (rest : List Nat),
    w.map digit ++ pads = past.reverse ++ d::rest → coefficient c past d % 5 = 0

private def pack (p : List Nat) :=
  back p 0 + 5*back p 1 + 25*back p 2 + 125*back p 3

private def next (h d : Nat) := (h*5)%625 + d

private def ok (c : Code) (h d : Nat) := decide (
  (tap c 0 d + tap c 1 (h%5) + tap c 2 ((h/5)%5) +
   tap c 3 ((h/25)%5) + tap c 4 ((h/125)%5))%5 = 0)

private def follow (c : Code) (h : Nat) : List Nat → Bool
  | [] => true
  | d::ds => ok c h d && follow c (next h d) ds

private def finish (c : Code) (h : Nat) := follow c h pads
private def accept (c : Code) (h : Nat) (w : List Letter) :=
  follow c h (w.map digit ++ pads)

private theorem back_lt (p : List Nat) (bound : ∀ d ∈ p, d<5) (i : Nat) : back p i<5 := by
  unfold back
  cases h : p[i]? with
  | none => decide
  | some v =>
    exact bound _ (List.mem_of_getElem? h)

private theorem pack_cons (p : List Nat) (d : Nat) (hb : ∀ i ∈ p, i<5) :
    pack (d::p)=next (pack p) d := by
  have h0 := back_lt p hb 0
  have h1 := back_lt p hb 1
  have h2 := back_lt p hb 2
  unfold pack next
  change d + 5*back p 0 + 25*back p 1 + 125*back p 2 = _
  omega

private theorem ok_pack (c : Code) (p : List Nat) (d : Nat)
    (hb : ∀ i ∈ p, i<5) (h : coefficient c p d % 5=0) :
    ok c (pack p) d=true := by
  have h0 := back_lt p hb 0
  have h1 := back_lt p hb 1
  have h2 := back_lt p hb 2
  have h3 := back_lt p hb 3
  unfold ok
  rw [show pack p % 5=back p 0 by unfold pack;omega,
      show pack p/5 % 5=back p 1 by unfold pack;omega,
      show pack p/25 % 5=back p 2 by unfold pack;omega,
      show pack p/125 % 5=back p 3 by unfold pack;omega]
  exact decide_eq_true h

private theorem valid_digits (word : List Letter) :
    ∀ d ∈ word.map digit ++ pads, d<5 := by
  intro d hd
  rcases List.mem_append.mp hd with hm | hp
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm
    unfold digit;omega
  · simp [pads] at hp;omega

private theorem accepts (c : Code) (w : List Letter) (he : modular c w) : accept c 0 w=true := by
  have aux (rest past : List Nat) (hs : w.map digit ++ pads = past.reverse ++ rest) :
      follow c (pack past) rest=true := by
    induction rest generalizing past with
    | nil => rfl
    | cons d ds ih =>
      have hb (v : Nat) (hv : v ∈ past) : v<5 := by
        apply valid_digits w
        rw [hs,List.mem_append];left;simpa using hv
      rw [follow,ok_pack c past d hb (he past d ds hs),Bool.true_and,←pack_cons past d hb]
      apply ih
      simpa using hs
  exact aux _ [] (by simp)

private def key : List Letter → Nat
  | [] => 1
  | a::as => 5*key as + digit a

private theorem key_pos (as : List Letter) : 0<key as := by
  cases as with
  | nil => decide
  | cons a as => simp only [key,digit];omega

private theorem key_inj (as bs : List Letter) (eq : key as=key bs) : as=bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have h:=key_pos bs
      simp only [key,digit] at eq
      omega
  | cons a as ih =>
    cases bs with
    | nil =>
      have h:=key_pos as
      simp only [key,digit] at eq
      omega
    | cons b bs =>
      simp only [key,digit] at eq
      have h : a=b := Fin.ext (by omega)
      rw [h,ih bs (by omega)]

abbrev Entry := Nat × Nat
private def linked (c : Code) (p : Nat) (a : Letter) (q : Nat) : Bool :=
  let extended := 5*p + digit a
  q==0 || (p != 0 && (q==extended ||
    (q==1 && allLetters.any (fun b => key (block c b).reverse == extended))))

private def checked (c : Code) (t : List Entry) : Bool :=
  t.contains (0,1) && t.all fun (h,p) =>
    (!finish c h || p==1) && allLetters.all fun a =>
      !ok c h (digit a) || t.any fun (j,q) => j == next h (digit a) && linked c p a q

private theorem realize (c : Code) (t : List Entry) (ht : checked c t=true)
    (w : List Letter) (h p : Nat) (hr : (h,p) ∈ t) (acc : accept c h w=true) :
    p≠0 ∧ ∀ pre : List Letter, key pre=p →
       ∃ outer : List Letter, pre.reverse ++ w = outer.flatMap (block c) := by
  have rules := (Bool.and_eq_true_iff.mp ht).2
  induction w generalizing h p with
  | nil =>
    have fin := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rules (h,p) hr)).1
    have yes : finish c h=true := acc
    have hp : p=1 := by simpa [yes] using fin
    refine ⟨by omega,?_⟩
    intro pre eq
    have z : key pre=key [] := by simpa [key,hp] using eq
    exact ⟨[],by simp [key_inj _ _ z]⟩
  | cons a w ih =>
    have ha : ok c h (digit a)=true ∧ accept c (next h (digit a)) w=true := Bool.and_eq_true_iff.mp acc
    have step := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rules (h,p) hr)).2
    have tar := List.all_eq_true.mp step a (inLetters a)
    simp only [ha.1,Bool.not_true,Bool.false_or] at tar
    obtain ⟨⟨j,q⟩,mem,edge⟩ := List.any_eq_true.mp tar
    obtain ⟨hj,hq⟩ := Bool.and_eq_true_iff.mp edge
    have id : j=next h (digit a) := beq_iff_eq.mp hj
    subst j
    have dest := ih _ _ mem ha.2
    have nz := dest.1
    unfold linked at hq
    have progress : p≠0 ∧ (q = 5*p+digit a ∨
        (q=1 ∧ ∃ b ∈ allLetters, key (block c b).reverse = 5*p+digit a)) := by
      simpa [nz,List.any_eq_true] using hq
    refine ⟨progress.1,?_⟩
    intro pre eq
    rcases progress.2 with nextPrefix | ⟨endPrefix,b,_,found⟩
    · obtain ⟨ow,hout⟩ := dest.2 (a::pre) (by simp [key,eq,nextPrefix])
      exact ⟨ow,by simpa using hout⟩
    · have matchKey : key (a::pre)=key (block c b).reverse := by simp [key,eq,found]
      have matchBlock := congrArg List.reverse (key_inj _ _ matchKey)
      have doneBlock : pre.reverse ++ [a]=block c b := by simpa using matchBlock
      obtain ⟨ow,hout⟩ := dest.2 [] (by simp [key,endPrefix])
      refine ⟨b::ow,?_⟩
      change w=ow.flatMap (block c) at hout
      rw [List.flatMap_cons,←doneBlock,←hout,List.append_assoc]
      rfl

private theorem certified_decode (c : Code) (tab : List Entry) (hc : checked c tab=true)
    (w : List Letter) (h : modular c w) : ∃ outer : List Letter, w=outer.flatMap (block c) := by
  have hr : (0,1) ∈ tab := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hc).1
  have r := (realize c tab hc w 0 1 hr (accepts c w h)).2 [] rfl
  simpa using r

-- BEGIN GENERATED QUARTIC STATE CERTIFICATES

set_option Elab.async false

private def filterCase0 : Code := ⟨2, [1, 1, 0, 2, 3], 0xd3, 0x25f, 0x33a⟩

private def states0 : List Entry := [
  (0,1), (2,7), (3,8), (11,36), (19,44), (57,182),
  (58,183), (97,222), (98,223), (167,113917), (168,0), (181,4556),
  (182,182), (183,183), (189,574564), (197,7), (198,8), (207,7),
  (208,8), (214,569589), (221,4596), (222,222), (223,223), (242,0),
  (243,138993), (282,0), (283,22783), (286,911), (294,919), (297,0),
  (298,27798), (322,2872822), (323,0), (332,3499707), (333,0), (361,36),
  (364,1), (366,1), (369,44), (411,36), (414,1), (416,1),
  (419,44), (447,0), (448,2847948), (457,0), (458,3474833), (482,22982),
  (483,0), (486,1111), (494,1119), (497,27997), (498,0), (537,114912),
  (538,0), (557,182), (558,183), (559,5559), (566,699941), (572,7),
  (573,8), (582,7), (583,8), (591,694966), (597,222), (598,223),
  (599,5599), (612,0), (613,139988)
]

set_option maxHeartbeats 0 in
private theorem verified0 : checked filterCase0 states0 = true := by decide

private def filterCase1 : Code := ⟨2, [1, 1, 0, 3, 2], 0xd3, 0x26f, 0xf5⟩

private def states1 : List Entry := [
  (0,1), (1,6), (4,9), (7,32), (23,48), (36,161),
  (39,164), (116,241), (119,244), (166,0), (169,2523919), (182,807),
  (186,30186), (189,0), (191,20191), (194,0), (198,823), (207,32),
  (208,1), (222,1), (223,48), (236,0), (239,3773364), (286,161),
  (288,4038), (289,164), (291,6), (294,9), (297,754672), (306,0),
  (309,150934), (331,100956), (334,0), (361,6), (364,9), (366,241),
  (368,4118), (369,244), (372,764747), (408,504783), (411,161), (412,6037),
  (414,164), (416,6), (419,9), (446,0), (449,152949), (471,102971),
  (474,0), (483,514858), (486,6), (489,9), (491,241), (492,6117),
  (494,244), (541,2574291), (544,0), (557,32), (558,1), (572,1),
  (573,48), (582,1207), (586,0), (589,30589), (591,0), (594,20594),
  (598,1223), (611,3823736), (614,0)
]

set_option maxHeartbeats 0 in
private theorem verified1 : checked filterCase1 states1 = true := by decide

private def filterCase2 : Code := ⟨2, [1, 2, 0, 1, 3], 0x2f, 0x1f9, 0x1ae⟩

private def states2 : List Entry := [
  (0,1), (2,7), (3,8), (12,0), (13,38), (17,42),
  (18,0), (62,0), (63,0), (67,0), (68,193), (87,212),
  (88,0), (92,0), (93,0), (172,7), (173,8), (181,3020181),
  (182,120807), (183,0), (187,0), (188,0), (192,0), (193,193),
  (199,0), (206,0), (207,0), (208,120833), (212,212), (213,0),
  (217,0), (218,0), (224,3020849), (237,0), (238,38), (242,42),
  (243,0), (284,1), (286,604036), (291,0), (311,0), (316,0),
  (322,5322), (323,5323), (336,0), (341,966), (347,0), (348,0),
  (361,665361), (364,26614), (366,0), (369,26619), (411,24161), (414,0),
  (416,24166), (419,604169), (432,0), (433,0), (439,1064), (444,0),
  (457,4832), (458,4833), (464,0), (469,0), (489,0), (494,665494),
  (496,1), (537,0), (538,38), (542,42), (543,0), (556,3326806),
  (562,0), (563,0), (567,0), (568,193), (572,133072), (573,0),
  (574,0), (581,0), (587,212), (588,0), (592,0), (593,0),
  (597,0), (598,133098), (599,3327474), (607,7), (608,8)
]

set_option maxHeartbeats 0 in
private theorem verified2 : checked filterCase2 states2 = true := by decide

private def filterCase3 : Code := ⟨2, [1, 2, 0, 4, 2], 0x2f, 0x251, 0x1f9⟩

private def states3 : List Entry := [
  (0,1), (1,6), (4,9), (6,0), (9,34), (21,46),
  (24,0), (31,0), (34,0), (46,0), (49,174), (106,231),
  (109,0), (121,0), (124,0), (158,0), (161,5786), (164,5789),
  (173,0), (182,28932), (183,723308), (197,28947), (198,0), (208,545833),
  (217,1), (223,0), (233,0), (236,0), (239,0), (248,873),
  (281,0), (284,0), (286,144661), (287,0), (289,0), (293,3616543),
  (296,0), (299,174), (316,6), (319,9), (331,0), (334,34),
  (346,46), (349,0), (356,231), (359,0), (361,0), (362,3618487),
  (364,144739), (368,0), (371,0), (374,0), (406,0), (409,0),
  (412,0), (416,109166), (418,2729168), (419,0), (421,0), (424,174),
  (431,0), (434,34), (446,46), (449,0), (461,6), (464,9),
  (481,231), (484,0), (487,2731112), (491,0), (493,0), (494,109244),
  (496,0), (499,0), (532,1157), (541,0), (544,0), (547,0),
  (557,0), (563,1), (572,723697), (582,0), (583,21833), (597,546222),
  (598,21848), (607,0), (616,4366), (619,4369), (622,0)
]

set_option maxHeartbeats 0 in
private theorem verified3 : checked filterCase3 states3 = true := by decide

private def filterCase4 : Code := ⟨2, [1, 3, 0, 1, 2], 0x2f, 0xfb, 0x353⟩

private def states4 : List Entry := [
  (0,1), (1,6), (4,9), (6,31), (9,0), (21,0),
  (24,49), (31,0), (34,159), (46,0), (49,0), (106,0),
  (109,0), (121,246), (124,0), (157,0), (161,0), (164,0),
  (172,797), (182,498307), (193,1), (197,0), (207,770832), (208,30833),
  (222,0), (223,30848), (232,0), (236,3986), (239,3989), (247,0),
  (281,0), (284,159), (286,99661), (288,2491538), (289,0), (292,0),
  (296,0), (299,0), (306,31), (309,0), (321,0), (324,49),
  (341,6), (344,9), (356,0), (359,0), (361,0), (363,0),
  (364,99739), (367,2493492), (371,246), (374,0), (406,0), (409,159),
  (413,3854163), (416,154166), (417,0), (419,0), (421,0), (424,0),
  (436,6), (439,9), (456,31), (459,0), (471,0), (474,49),
  (481,0), (484,0), (488,0), (491,0), (492,3856117), (494,154244),
  (496,246), (499,0), (533,0), (541,6166), (544,6169), (548,0),
  (557,19932), (558,0), (572,19947), (573,498698), (583,0), (587,1),
  (598,771223), (608,1233), (616,0), (619,0), (623,0)
]

set_option maxHeartbeats 0 in
private theorem verified4 : checked filterCase4 states4 = true := by decide

private def filterCase5 : Code := ⟨2, [1, 3, 0, 4, 3], 0x2f, 0x353, 0x304⟩

private def states5 : List Entry := [
  (0,1), (2,7), (3,8), (12,37), (13,0), (17,0),
  (18,43), (62,0), (63,188), (67,0), (68,0), (87,0),
  (88,0), (92,217), (93,0), (162,37), (163,0), (167,0),
  (168,43), (182,135807), (183,0), (184,0), (187,0), (188,188),
  (192,0), (193,0), (196,3395196), (207,0), (208,135833), (209,3395834),
  (212,0), (213,0), (217,217), (218,0), (221,0), (247,7),
  (248,8), (286,27161), (289,679039), (291,27166), (294,0), (314,0),
  (319,944), (322,0), (323,0), (339,0), (344,0), (347,4722),
  (348,4723), (356,1), (364,590364), (369,0), (411,0), (416,679166),
  (424,1), (432,5432), (433,5433), (436,0), (441,0), (457,0),
  (458,0), (461,1086), (466,0), (486,0), (489,23614), (491,590491),
  (494,23619), (532,7), (533,8), (559,0), (562,0), (563,188),
  (567,0), (568,0), (571,2951821), (572,118072), (573,0), (584,2952459),
  (587,0), (588,0), (592,217), (593,0), (596,0), (597,0),
  (598,118098), (612,37), (613,0), (617,0), (618,43)
]

set_option maxHeartbeats 0 in
private theorem verified5 : checked filterCase5 states5 = true := by decide

private def filterCase6 : Code := ⟨2, [1, 4, 0, 2, 2], 0xd3, 0xc5, 0x25f⟩

private def states6 : List Entry := [
  (0,1), (1,6), (4,9), (8,33), (22,47), (41,166),
  (44,169), (111,236), (114,239), (161,2648911), (164,0), (182,1),
  (183,33), (197,47), (198,1), (208,833), (211,0), (214,29589),
  (216,0), (219,20844), (222,847), (241,3742116), (244,0), (286,6),
  (289,9), (291,166), (292,5917), (294,169), (298,748423), (306,0),
  (309,149684), (331,105956), (334,0), (361,236), (362,5987), (364,239),
  (366,6), (369,9), (373,739748), (407,529782), (411,6), (414,9),
  (416,166), (418,4168), (419,169), (446,0), (449,147949), (471,104221),
  (474,0), (482,521107), (486,236), (488,4238), (489,239), (491,6),
  (494,9), (536,0), (539,2605539), (558,1183), (561,29936), (564,0),
  (566,21191), (569,0), (572,1197), (582,1), (583,33), (597,47),
  (598,1), (616,0), (619,3698744)
]

set_option maxHeartbeats 0 in
private theorem verified6 : checked filterCase6 states6 = true := by decide

private def filterCase7 : Code := ⟨2, [1, 4, 0, 3, 3], 0xd3, 0xf5, 0x190⟩

private def states7 : List Entry := [
  (0,1), (2,7), (3,8), (14,39), (16,41), (72,197),
  (73,198), (82,207), (83,208), (167,123917), (168,0), (182,7),
  (183,8), (186,618311), (197,197), (198,198), (199,5199), (207,207),
  (208,208), (209,5209), (211,619586), (222,7), (223,8), (242,0),
  (243,130243), (286,1), (289,39), (291,41), (294,1), (307,0),
  (308,3091558), (347,0), (348,3249723), (357,24732), (358,0), (364,989),
  (366,991), (372,25997), (373,0), (407,0), (408,24783), (414,1039),
  (416,1041), (422,0), (423,26048), (432,3097932), (433,0), (472,3256097),
  (473,0), (486,1), (489,39), (491,41), (494,1), (537,123662),
  (538,0), (557,7), (558,8), (569,649944), (571,4946), (572,197),
  (573,198), (581,4956), (582,207), (583,208), (594,651219), (597,7),
  (598,8), (612,0), (613,129988)
]

set_option maxHeartbeats 0 in
private theorem verified7 : checked filterCase7 states7 = true := by decide

private def filterCase8 : Code := ⟨3, [1, 1, 0, 2, 3], 0xd3, 0x25f, 0xc5⟩

private def states8 : List Entry := [
  (0,1), (1,6), (4,9), (7,32), (23,48), (36,161),
  (39,164), (116,241), (119,244), (166,2573291), (169,0), (182,807),
  (186,0), (189,20189), (191,0), (194,30194), (198,823), (207,32),
  (208,1), (222,1), (223,48), (236,3823986), (239,0), (283,514658),
  (286,161), (287,4037), (289,164), (291,6), (294,9), (321,100946),
  (324,0), (346,0), (349,150974), (358,504733), (361,6), (364,9),
  (366,241), (367,4117), (369,244), (411,161), (413,6038), (414,164),
  (416,6), (419,9), (422,764797), (431,102931), (434,0), (456,0),
  (459,152959), (486,6), (489,9), (491,241), (493,6118), (494,244),
  (497,754872), (541,0), (544,2523669), (557,32), (558,1), (572,1),
  (573,48), (582,1207), (586,20586), (589,0), (591,30591), (594,0),
  (598,1223), (611,0), (614,3774364)
]

set_option maxHeartbeats 0 in
private theorem verified8 : checked filterCase8 states8 = true := by decide

private def filterCase9 : Code := ⟨3, [1, 1, 0, 3, 2], 0xd3, 0x26f, 0x30a⟩

private def states9 : List Entry := [
  (0,1), (2,7), (3,8), (11,36), (19,44), (57,182),
  (58,183), (97,222), (98,223), (162,0), (163,138913), (182,182),
  (183,183), (184,4559), (191,694566), (197,7), (198,8), (207,7),
  (208,8), (216,699591), (222,222), (223,223), (224,4599), (237,113987),
  (238,0), (282,27782), (283,0), (286,911), (294,919), (297,22797),
  (298,0), (322,0), (323,2849698), (332,0), (333,3472833), (361,36),
  (364,1), (366,1), (369,44), (411,36), (414,1), (416,1),
  (419,44), (447,2874822), (448,0), (457,3497957), (458,0), (482,0),
  (483,27983), (486,1111), (494,1119), (497,0), (498,22998), (542,0),
  (543,139918), (556,5556), (557,182), (558,183), (564,569939), (572,7),
  (573,8), (582,7), (583,8), (589,574964), (596,5596), (597,222),
  (598,223), (617,114992), (618,0)
]

set_option maxHeartbeats 0 in
private theorem verified9 : checked filterCase9 states9 = true := by decide

private def filterCase10 : Code := ⟨3, [1, 2, 0, 1, 3], 0x2f, 0x1f9, 0x251⟩

private def states10 : List Entry := [
  (0,1), (1,6), (4,9), (6,0), (9,34), (21,46),
  (24,0), (31,0), (34,0), (46,0), (49,174), (106,231),
  (109,0), (121,0), (124,0), (157,0), (166,5791), (169,5794),
  (172,0), (182,545182), (188,1), (197,0), (207,723957), (208,28958),
  (222,0), (223,28973), (232,0), (241,0), (244,0), (247,872),
  (281,0), (284,0), (286,109036), (287,2725912), (289,0), (293,0),
  (296,0), (299,174), (316,6), (319,9), (331,0), (334,34),
  (346,46), (349,0), (356,231), (359,0), (361,0), (362,0),
  (364,109114), (368,2727868), (371,0), (374,0), (406,0), (409,0),
  (412,3619787), (416,144791), (418,0), (419,0), (421,0), (424,174),
  (431,0), (434,34), (446,46), (449,0), (461,6), (464,9),
  (481,231), (484,0), (487,0), (491,0), (493,3621743), (494,144869),
  (496,0), (499,0), (533,1158), (536,0), (539,0), (548,0),
  (557,21807), (558,0), (572,21822), (573,545573), (583,0), (592,1),
  (598,724348), (608,0), (611,4361), (614,4364), (623,0)
]

set_option maxHeartbeats 0 in
private theorem verified10 : checked filterCase10 states10 = true := by decide

private def filterCase11 : Code := ⟨3, [1, 2, 0, 4, 2], 0x2f, 0x251, 0x206⟩

private def states11 : List Entry := [
  (0,1), (2,7), (3,8), (12,0), (13,38), (17,42),
  (18,0), (62,0), (63,0), (67,0), (68,193), (87,212),
  (88,0), (92,0), (93,0), (172,7), (173,8), (181,0),
  (182,132682), (183,0), (187,0), (188,0), (192,0), (193,193),
  (199,3317074), (206,3317706), (207,0), (208,132708), (212,212), (213,0),
  (217,0), (218,0), (224,0), (237,0), (238,38), (242,42),
  (243,0), (286,26536), (289,663414), (291,26541), (294,0), (307,5307),
  (308,5308), (314,0), (319,0), (332,0), (333,0), (339,0),
  (344,969), (364,605989), (369,0), (371,1), (409,1), (411,0),
  (416,663541), (436,1061), (441,0), (447,0), (448,0), (461,0),
  (466,0), (472,4847), (473,4848), (486,0), (489,24239), (491,606116),
  (494,24244), (537,0), (538,38), (542,42), (543,0), (556,0),
  (562,0), (563,0), (567,0), (568,193), (572,121197), (573,0),
  (574,3029949), (581,3030581), (587,212), (588,0), (592,0), (593,0),
  (597,0), (598,121223), (599,0), (607,7), (608,8)
]

set_option maxHeartbeats 0 in
private theorem verified11 : checked filterCase11 states11 = true := by decide

private def filterCase12 : Code := ⟨3, [1, 3, 0, 1, 2], 0x2f, 0xfb, 0xac⟩

private def states12 : List Entry := [
  (0,1), (2,7), (3,8), (12,37), (13,0), (17,0),
  (18,43), (62,0), (63,188), (67,0), (68,0), (87,0),
  (88,0), (92,217), (93,0), (162,37), (163,0), (167,0),
  (168,43), (182,117682), (183,0), (184,2942059), (187,0), (188,188),
  (192,0), (193,0), (196,0), (207,0), (208,117708), (209,0),
  (212,0), (213,0), (217,217), (218,0), (221,2942721), (247,7),
  (248,8), (286,588411), (291,0), (299,1), (307,0), (308,0),
  (311,0), (316,941), (332,4707), (333,4708), (336,0), (341,0),
  (361,680986), (364,27239), (366,0), (369,27244), (411,23536), (414,0),
  (416,23541), (419,588544), (439,0), (444,0), (447,5447), (448,5448),
  (464,1089), (469,0), (472,0), (473,0), (481,1), (489,0),
  (494,681119), (532,7), (533,8), (559,3404934), (562,0), (563,188),
  (567,0), (568,0), (571,0), (572,136197), (573,0), (584,0),
  (587,0), (588,0), (592,217), (593,0), (596,3405596), (597,0),
  (598,136223), (612,37), (613,0), (617,0), (618,43)
]

set_option maxHeartbeats 0 in
private theorem verified12 : checked filterCase12 states12 = true := by decide

private def filterCase13 : Code := ⟨3, [1, 3, 0, 4, 3], 0x2f, 0x353, 0xfb⟩

private def states13 : List Entry := [
  (0,1), (1,6), (4,9), (6,31), (9,0), (21,0),
  (24,49), (31,0), (34,159), (46,0), (49,0), (106,0),
  (109,0), (121,246), (124,0), (158,0), (166,0), (169,0),
  (173,798), (182,30807), (183,770183), (197,30822), (198,0), (208,498958),
  (212,1), (223,0), (233,0), (241,3991), (244,3994), (248,0),
  (281,0), (284,159), (286,154036), (288,0), (289,0), (292,3850917),
  (296,0), (299,0), (306,31), (309,0), (321,0), (324,49),
  (341,6), (344,9), (356,0), (359,0), (361,0), (363,3852863),
  (364,154114), (367,0), (371,246), (374,0), (406,0), (409,159),
  (413,0), (416,99791), (417,2494792), (419,0), (421,0), (424,0),
  (436,6), (439,9), (456,31), (459,0), (471,0), (474,49),
  (481,0), (484,0), (488,2496738), (491,0), (492,0), (494,99869),
  (496,246), (499,0), (532,0), (536,6161), (539,6164), (547,0),
  (557,0), (568,1), (572,770572), (582,0), (583,19958), (597,499347),
  (598,19973), (607,1232), (611,0), (614,0), (622,0)
]

set_option maxHeartbeats 0 in
private theorem verified13 : checked filterCase13 states13 = true := by decide

private def filterCase14 : Code := ⟨3, [1, 4, 0, 2, 2], 0xd3, 0xc5, 0x1a0⟩

private def states14 : List Entry := [
  (0,1), (2,7), (3,8), (14,39), (16,41), (72,197),
  (73,198), (82,207), (83,208), (162,0), (163,130163), (182,7),
  (183,8), (194,650819), (196,5196), (197,197), (198,198), (206,5206),
  (207,207), (208,208), (219,649594), (222,7), (223,8), (237,123987),
  (238,0), (286,1), (289,39), (291,41), (294,1), (307,3099682),
  (308,0), (347,3254097), (348,0), (357,0), (358,25983), (364,989),
  (366,991), (372,0), (373,24748), (407,26032), (408,0), (414,1039),
  (416,1041), (422,24797), (423,0), (432,0), (433,3093558), (472,0),
  (473,3247973), (486,1), (489,39), (491,41), (494,1), (542,0),
  (543,129918), (557,7), (558,8), (561,619936), (572,197), (573,198),
  (574,4949), (582,207), (583,208), (584,4959), (586,618711), (597,7),
  (598,8), (617,123742), (618,0)
]

set_option maxHeartbeats 0 in
private theorem verified14 : checked filterCase14 states14 = true := by decide

private def filterCase15 : Code := ⟨3, [1, 4, 0, 3, 3], 0xd3, 0xf5, 0x26f⟩

private def states15 : List Entry := [
  (0,1), (1,6), (4,9), (8,33), (22,47), (41,166),
  (44,169), (111,236), (114,239), (161,0), (164,2604539), (182,1),
  (183,33), (197,47), (198,1), (208,833), (211,20836), (214,0),
  (216,29591), (219,0), (222,847), (241,0), (244,3698994), (282,520907),
  (286,6), (289,9), (291,166), (293,5918), (294,169), (321,105946),
  (324,0), (346,0), (349,149724), (357,529732), (361,236), (363,5988),
  (364,239), (366,6), (369,9), (411,6), (414,9), (416,166),
  (417,4167), (419,169), (423,739798), (431,104181), (434,0), (456,0),
  (459,147959), (486,236), (487,4237), (489,239), (491,6), (494,9),
  (498,748623), (536,2648661), (539,0), (558,1183), (561,0), (564,21189),
  (566,0), (569,29944), (572,1197), (582,1), (583,33), (597,47),
  (598,1), (616,3743116), (619,0)
]

set_option maxHeartbeats 0 in
private theorem verified15 : checked filterCase15 states15 = true := by decide

private def certificates : List (Code × List Entry) := [
  (filterCase0,states0), (filterCase1,states1), (filterCase2,states2), (filterCase3,states3), (filterCase4,states4), (filterCase5,states5), (filterCase6,states6), (filterCase7,states7), (filterCase8,states8), (filterCase9,states9), (filterCase10,states10), (filterCase11,states11), (filterCase12,states12), (filterCase13,states13), (filterCase14,states14), (filterCase15,states15)
]

private theorem same_domain : certificates.map Prod.fst = codes := by rfl

private theorem tables_valid : certificates.all (fun (c,t) => checked c t)=true := by
  simp only [certificates,List.all_cons,List.all_nil,
    verified0, verified1, verified2, verified3, verified4, verified5, verified6, verified7, verified8, verified9, verified10, verified11, verified12, verified13, verified14, verified15,Bool.and_self]

/-- All lengths, all sixteen listed filter/root cases. -/
theorem modular_implies_blocks (c : Code) (hc : c ∈ codes) (w : List Letter)
    (he : modular c w) : ∃ outer : List Letter, w=outer.flatMap (block c) := by
  rw [←same_domain] at hc
  obtain ⟨⟨d,t⟩,mem,eq⟩ := List.mem_map.mp hc
  change d=c at eq
  subst d
  exact certified_decode c t (List.all_eq_true.mp tables_valid _ mem) w he

#print axioms modular_implies_blocks
-- END GENERATED QUARTIC STATE CERTIFICATES

end FilterLanguage
