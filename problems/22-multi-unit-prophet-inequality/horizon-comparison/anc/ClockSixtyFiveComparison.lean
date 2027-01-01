import ClockSixtyFiveStart
import Comparison.Earlier
import ClockSixtyFiveBand00
import ClockSixtyFiveBand01
import ClockSixtyFiveBand02
import ClockSixtyFiveQuick03
import ClockSixtyFiveQuick04
import ClockSixtyFiveQuick05
import ClockSixtyFiveQuick06
import ClockSixtyFiveQuick07
import ClockSixtyFiveQuick08
import ClockSixtyFiveQuick09
import ClockSixtyFiveQuick10
import ClockSixtyFiveQuick11
import ClockSixtyFiveQuick12
import ClockSixtyFiveQuick13
import ClockSixtyFiveQuick14
import ClockSixtyFiveQuick15
import ClockSixtyFiveQuick16
import ClockSixtyFiveQuick17
import ClockSixtyFiveQuick18
import ClockSixtyFiveQuick19
import ClockSixtyFiveQuick20
import ClockSixtyFiveQuick21
import ClockSixtyFiveQuick22
import ClockSixtyFiveQuick23
import ClockSixtyFiveQuick24
import ClockSixtyFiveQuick25
namespace Prophet58.Encounter.Wait.Integer.ClockSixtyFive
open Prophet58 Prophet58.IID Prophet58.Encounter Prophet58.Encounter.Wait
open Prophet58.Encounter.Wait.Integer Prophet58.Channel Prophet58.Affine MeasureTheory Set
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 6600
set_option Elab.async false

def a25 : Interval := ⟨1396,302286285823843196928,r051,r052,n075,n076,n077⟩
theorem a25ok : a25.ok spec 19008 height r050 = true := by
  exact three_nodes (d:=1396) (f:=302286285823843196928) (by decide +kernel) n075ok n076ok n077ok

theorem path25 : walk spec height 19008 r050 [a25] 843983310020170205822976 = true := by
  exact walk_last a25ok (by decide +kernel)

def a24 : Interval := ⟨1262,143464984910495219712,r049,r050,n072,n073,n074⟩
theorem a24ok : a24.ok spec 16484 height r048 = true := by
  exact three_nodes (d:=1262) (f:=143464984910495219712) (by decide +kernel) n072ok n073ok n074ok

theorem path24 : walk spec height 16484 r048 [a24,a25] 1206088931934260140376064 = true := by
  exact walk_step a24ok (by decide +kernel) path25

def a23 : Interval := ⟨1138,277940717631535489024,r047,r048,n069,n070,n071⟩
theorem a23ok : a23.ok spec 14208 height r046 = true := by
  exact three_nodes (d:=1138) (f:=277940717631535489024) (by decide +kernel) n069ok n070ok n071ok

theorem path23 : walk spec height 14208 r046 [a23,a24,a25] 1838682005263634913394688 = true := by
  exact walk_step a23ok (by decide +kernel) path24

def a22 : Interval := ⟨1021,277940596504380186624,r045,r046,n066,n067,n068⟩
theorem a22ok : a22.ok spec 12166 height r044 = true := by
  exact three_nodes (d:=1021) (f:=277940596504380186624) (by decide +kernel) n066ok n067ok n068ok

theorem path22 : walk spec height 12166 r044 [a22,a23,a24,a25] 2406236703325579254480896 = true := by
  exact walk_step a22ok (by decide +kernel) path23

def a21 : Interval := ⟨912,206838760493096189952,r043,r044,n063,n064,n065⟩
theorem a21ok : a21.ok spec 10342 height r042 = true := by
  exact three_nodes (d:=912) (f:=206838760493096189952) (by decide +kernel) n063ok n064ok n065ok

theorem path21 : walk spec height 10342 r042 [a21,a22,a23,a24,a25] 2783510602464986704953344 = true := by
  exact walk_step a21ok (by decide +kernel) path22

def a20 : Interval := ⟨809,232050506720903643136,r041,r042,n060,n061,n062⟩
theorem a20ok : a20.ok spec 8724 height r040 = true := by
  exact three_nodes (d:=809) (f:=232050506720903643136) (by decide +kernel) n060ok n061ok n062ok

theorem path20 : walk spec height 8724 r040 [a20,a21,a22,a23,a24,a25] 3158968322339408799547392 = true := by
  exact walk_step a20ok (by decide +kernel) path21

def a19 : Interval := ⟨714,314280837309860282368,r039,r040,n057,n058,n059⟩
theorem a19ok : a19.ok spec 7296 height r038 = true := by
  exact three_nodes (d:=714) (f:=314280837309860282368) (by decide +kernel) n057ok n058ok n059ok

theorem path19 : walk spec height 7296 r038 [a19,a20,a21,a22,a23,a24,a25] 3607761358017889282768896 = true := by
  exact walk_step a19ok (by decide +kernel) path20

def a18 : Interval := ⟨626,371669616611429720064,r037,r038,n054,n055,n056⟩
theorem a18ok : a18.ok spec 6044 height r036 = true := by
  exact three_nodes (d:=626) (f:=371669616611429720064) (by decide +kernel) n054ok n055ok n056ok

theorem path18 : walk spec height 6044 r036 [a18,a19,a20,a21,a22,a23,a24,a25] 4073091718015399292289024 = true := by
  exact walk_step a18ok (by decide +kernel) path19

def a17 : Interval := ⟨546,372376589605698928640,r035,r036,n051,n052,n053⟩
theorem a17ok : a17.ok spec 4952 height r034 = true := by
  exact three_nodes (d:=546) (f:=372376589605698928640) (by decide +kernel) n051ok n052ok n053ok

theorem path17 : walk spec height 4952 r034 [a17,a18,a19,a20,a21,a22,a23,a24,a25] 4479726953864822522363904 = true := by
  exact walk_step a17ok (by decide +kernel) path18

def a16 : Interval := ⟨470,372378220878630313984,r033,r034,n048,n049,n050⟩
theorem a16ok : a16.ok spec 4012 height r032 = true := by
  exact three_nodes (d:=470) (f:=372378220878630313984) (by decide +kernel) n048ok n049ok n050ok

theorem path16 : walk spec height 4012 r032 [a16,a17,a18,a19,a20,a21,a22,a23,a24,a25] 4829762481490735017508864 = true := by
  exact walk_step a16ok (by decide +kernel) path17

def a15 : Interval := ⟨403,316839408958716706816,r031,r032,n045,n046,n047⟩
theorem a15ok : a15.ok spec 3206 height r030 = true := by
  exact three_nodes (d:=403) (f:=316839408958716706816) (by decide +kernel) n045ok n046ok n047ok

theorem path15 : walk spec height 3206 r030 [a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25] 5085135045111460683202560 = true := by
  exact walk_step a15ok (by decide +kernel) path16

def a14 : Interval := ⟨341,300548160194057584640,r029,r030,n042,n043,n044⟩
theorem a14ok : a14.ok spec 2524 height r028 = true := by
  exact three_nodes (d:=341) (f:=300548160194057584640) (by decide +kernel) n042ok n043ok n044ok

theorem path14 : walk spec height 2524 r028 [a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25] 5290108890363807955927040 = true := by
  exact walk_step a14ok (by decide +kernel) path15

def a13 : Interval := ⟨286,241523946519877632000,r027,r028,n039,n040,n041⟩
theorem a13ok : a13.ok spec 1952 height r026 = true := by
  exact three_nodes (d:=286) (f:=241523946519877632000) (by decide +kernel) n039ok n040ok n041ok

theorem path13 : walk spec height 1952 r026 [a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25] 5428260587773177961431040 = true := by
  exact walk_step a13ok (by decide +kernel) path14

def a12 : Interval := ⟨236,172581977784728092672,r025,r026,n036,n037,n038⟩
theorem a12ok : a12.ok spec 1480 height r024 = true := by
  exact three_nodes (d:=236) (f:=172581977784728092672) (by decide +kernel) n036ok n037ok n038ok

theorem path12 : walk spec height 1480 r024 [a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25] 5509719281287569621172224 = true := by
  exact walk_step a12ok (by decide +kernel) path13

def a11 : Interval := ⟨191,152497969919241043968,r023,r024,n033,n034,n035⟩
theorem a11ok : a11.ok spec 1098 height r022 = true := by
  exact three_nodes (d:=191) (f:=152497969919241043968) (by decide +kernel) n033ok n034ok n035ok

theorem path11 : walk spec height 1098 r022 [a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25] 5567973505796719699968000 = true := by
  exact walk_step a11ok (by decide +kernel) path12

def a10 : Interval := ⟨153,491982856811696160768,r021,r022,n030,n031,n032⟩
theorem a10ok : a10.ok spec 792 height r020 = true := by
  exact three_nodes (d:=153) (f:=491982856811696160768) (by decide +kernel) n030ok n031ok n032ok

theorem path10 : walk spec height 792 r020 [a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25] 5718520259981098725163008 = true := by
  exact walk_step a10ok (by decide +kernel) path11

def a09 : Interval := ⟨120,400432279532465782784,r019,r020,n027,n028,n029⟩
theorem a09ok : a09.ok spec 552 height r018 = true := by
  exact three_nodes (d:=120) (f:=400432279532465782784) (by decide +kernel) n027ok n028ok n029ok

theorem path09 : walk spec height 552 r018 [a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25] 5814624007068890513031168 = true := by
  exact walk_step a09ok (by decide +kernel) path10

def a08 : Interval := ⟨90,639952727610150895616,r017,r018,n024,n025,n026⟩
theorem a08ok : a08.ok spec 372 height r016 = true := by
  exact three_nodes (d:=90) (f:=639952727610150895616) (by decide +kernel) n024ok n025ok n026ok

theorem path08 : walk spec height 372 r016 [a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25] 5929815498038717674242048 = true := by
  exact walk_step a08ok (by decide +kernel) path09

def a07 : Interval := ⟨67,686835631072288096256,r015,r016,n021,n022,n023⟩
theorem a07ok : a07.ok spec 238 height r014 = true := by
  exact three_nodes (d:=67) (f:=686835631072288096256) (by decide +kernel) n021ok n022ok n023ok

theorem path07 : walk spec height 238 r014 [a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25] 6021851472602404279140352 = true := by
  exact walk_step a07ok (by decide +kernel) path08

def a06 : Interval := ⟨47,1215597695970031648768,r013,r014,n018,n019,n020⟩
theorem a06ok : a06.ok spec 144 height r012 = true := by
  exact three_nodes (d:=47) (f:=1215597695970031648768) (by decide +kernel) n018ok n019ok n020ok

theorem path06 : walk spec height 144 r012 [a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25] 6136117656023587254124544 = true := by
  exact walk_step a06ok (by decide +kernel) path07

def a05 : Interval := ⟨31,13616288332003364061184,r011,r012,n015,n016,n017⟩
theorem a05ok : a05.ok spec 82 height r010 = true := by
  exact three_nodes (d:=31) (f:=13616288332003364061184) (by decide +kernel) n015ok n016ok n017ok

theorem path05 : walk spec height 82 r010 [a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25] 6980327532607795825917952 = true := by
  exact walk_step a05ok (by decide +kernel) path06

def a04 : Interval := ⟨19,22999442358977155448832,r009,r010,n012,n013,n014⟩
theorem a04ok : a04.ok spec 44 height r008 = true := by
  exact three_nodes (d:=19) (f:=22999442358977155448832) (by decide +kernel) n012ok n013ok n014ok

theorem path04 : walk spec height 44 r008 [a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25] 7854306342248927732973568 = true := by
  exact walk_step a04ok (by decide +kernel) path05

def a03 : Interval := ⟨11,67536330904474394247168,r007,r008,n009,n010,n011⟩
theorem a03ok : a03.ok spec 22 height r006 = true := by
  exact three_nodes (d:=11) (f:=67536330904474394247168) (by decide +kernel) n009ok n010ok n011ok

theorem path03 : walk spec height 22 r006 [a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25] 9340105622147364406411264 = true := by
  exact walk_step a03ok (by decide +kernel) path04

def a02 : Interval := ⟨6,131274393194377707143168,r005,r006,n006,n007,n008⟩
theorem a02ok : a02.ok spec 10 height r004 = true := by
  exact three_nodes (d:=6) (f:=131274393194377707143168) (by decide +kernel) n006ok n007ok n008ok

theorem path02 : walk spec height 10 r004 [a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25] 10915398340479896892129280 = true := by
  exact walk_step a02ok (by decide +kernel) path03

def a01 : Interval := ⟨2,448404191976744122482688,r003,r004,n003,n004,n005⟩
theorem a01ok : a01.ok spec 6 height r002 = true := by
  exact three_nodes (d:=2) (f:=448404191976744122482688) (by decide +kernel) n003ok n004ok n005ok

theorem path01 : walk spec height 6 r002 [a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25] 12709015108386873382060032 = true := by
  exact walk_step a01ok (by decide +kernel) path02

def a00 : Interval := ⟨1,717147872378782170939392,r001,r002,n000,n001,n002⟩
theorem a00ok : a00.ok spec 4 height r000 = true := by
  exact three_nodes (d:=1) (f:=717147872378782170939392) (by decide +kernel) n000ok n001ok n002ok

theorem path00 : walk spec height 4 r000 [a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25] 14143310853144437723938816 = true := by
  exact walk_step a00ok (by decide +kernel) path01

def panels : List Interval := [a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25]

theorem checked : Integer.valid spec initial height 14143310853144437723938816 r000 panels = true := by
  exact assemble (by decide +kernel) initial_ok path00

#print axioms checked

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  (ν : Measure Ω) (ν' : Measure Ω') [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
  {K T : ℕ}

theorem all_later
    (a : 59 ≤ K) (b : K ≤ 68) (length : 6200 ≤ T+1-K) :
    Real.sqrt ((K:ℝ)/(((T:ℝ)+1)*((T:ℝ)+1-K))) / (14000*T) <
      Capacity.value ν K T - Capacity.value ν' K (T+1) :=
  Capacity.Credit.range_test ν ν' (start:=initial) (X:=r000) (ls:=panels) checked a b length

theorem stronger
    (a : 63 ≤ K) (b : K ≤ 66) (length : 6200 ≤ T+1-K) :
    Real.sqrt ((K:ℝ)/(((T:ℝ)+1)*((T:ℝ)+1-K))) / (400*T) <
      Capacity.value ν K T - Capacity.value ν' K (T+1) :=
  Capacity.Credit.stronger_test ν ν' (start:=initial) (X:=r000) (ls:=panels) checked a b length

theorem earlier
    (a : 61 ≤ K) (b : K ≤ 66) (length : 6100 ≤ T+1-K) :
    Real.sqrt ((K:ℝ)/(((T:ℝ)+1)*((T:ℝ)+1-K))) / (2000*T) <
      Capacity.value ν K T - Capacity.value ν' K (T+1) :=
  Capacity.Credit.earlier_test ν ν' (start:=initial) (X:=r000) (ls:=panels) checked a b length

#print axioms earlier
#print axioms all_later
#print axioms stronger

end
end Prophet58.Encounter.Wait.Integer.ClockSixtyFive
