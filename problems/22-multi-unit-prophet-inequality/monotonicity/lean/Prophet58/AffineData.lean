import Prophet58.AffineData00
import Prophet58.AffineData01
import Prophet58.AffineData02
import Prophet58.AffineData03
import Prophet58.AffineData04
import Prophet58.AffineData05
import Prophet58.AffineData06
import Prophet58.AffineData07
import Prophet58.AffineData08
import Prophet58.AffineData09
import Prophet58.AffineData10
import Prophet58.AffineData11
import Prophet58.AffineData12
import Prophet58.AffineData13
import Prophet58.AffineData14
import Prophet58.AffineData15
import Prophet58.AffineData16
import Prophet58.AffineData17
import Prophet58.AffineData18
import Prophet58.AffineData19
import Prophet58.AffineData20
import Prophet58.AffineData21
import Prophet58.AffineData22
import Prophet58.AffineData23
import Prophet58.AffineData24
import Prophet58.AffineData25
import Prophet58.AffineData26
import Prophet58.AffineSpan

namespace Prophet58.Affine.Grid

set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

theorem cover04 : Span 4 4 0 :=
  join (span 4 4 6 (q := 768731) (c := 232556846815) grid002 (by decide +kernel))
    (join (span 4 7 14 (q := 877524) (c := 240392928601) grid003 (by decide +kernel))
      (join (span 4 15 40 (q := 951354) (c := 245707914514) grid004 (by decide +kernel))
        ((span 4 41 0 (q := 1000000) (c := 247994556641) grid005 (by decide +kernel)))))

theorem cover05 : Span 5 4 0 :=
  join (span 5 4 6 (q := 727377) (c := 255790769460) grid006 (by decide +kernel))
    (join (span 5 7 11 (q := 819139) (c := 269109191039) grid007 (by decide +kernel))
      (join (span 5 12 21 (q := 891664) (c := 277581736210) grid008 (by decide +kernel))
        (join (span 5 22 63 (q := 959615) (c := 283216745848) grid009 (by decide +kernel))
          ((span 5 64 0 (q := 1000000) (c := 287561051177) grid010 (by decide +kernel))))))

theorem cover06 : Span 6 4 0 :=
  join (span 6 4 5 (q := 656227) (c := 273495967119) grid011 (by decide +kernel))
    (join (span 6 6 8 (q := 738677) (c := 287351839085) grid012 (by decide +kernel))
      (join (span 6 9 14 (q := 822886) (c := 298432696759) grid013 (by decide +kernel))
        (join (span 6 15 21 (q := 870686) (c := 308577341088) grid014 (by decide +kernel))
          (join (span 6 22 40 (q := 925585) (c := 313832789213) grid015 (by decide +kernel))
            (join (span 6 41 99 (q := 967839) (c := 319278847328) grid016 (by decide +kernel))
              ((span 6 100 0 (q := 1000000) (c := 323086007716) grid017 (by decide +kernel))))))))

theorem cover07 : Span 7 4 0 :=
  join (span 7 4 5 (q := 621773) (c := 287481179239) grid018 (by decide +kernel))
    (join (span 7 6 8 (q := 707347) (c := 304701167416) grid019 (by decide +kernel))
      (join (span 7 9 11 (q := 760192) (c := 319078327507) grid020 (by decide +kernel))
        (join (span 7 12 14 (q := 796845) (c := 327424338207) grid021 (by decide +kernel))
          (join (span 7 15 26 (q := 874512) (c := 332869767506) grid022 (by decide +kernel))
            (join (span 7 27 50 (q := 928481) (c := 343448452711) grid023 (by decide +kernel))
              (join (span 7 51 129 (q := 970393) (c := 350232153222) grid024 (by decide +kernel))
                ((span 7 130 0 (q := 1000000) (c := 355099692255) grid025 (by decide +kernel)))))))))

theorem cover08 : Span 8 4 0 :=
  join (span 8 4 4 (q := 546851) (c := 298828235012) grid026 (by decide +kernel))
    (join (span 8 5 5 (q := 588633) (c := 310270399446) grid027 (by decide +kernel))
      (join (span 8 6 7 (q := 653083) (c := 319078345293) grid028 (by decide +kernel))
        (join (span 8 8 9 (q := 698568) (c := 331800000000) grid029 (by decide +kernel))
          (join (span 8 10 14 (q := 773664) (c := 340569240201) grid030 (by decide +kernel))
            (join (span 8 15 21 (q := 831289) (c := 353931204665) grid031 (by decide +kernel))
              (join (span 8 22 32 (q := 879437) (c := 363631721742) grid032 (by decide +kernel))
                (join (span 8 33 63 (q := 933210) (c := 371225952297) grid033 (by decide +kernel))
                  (join (span 8 64 159 (q := 971896) (c := 379163888888) grid034 (by decide +kernel))
                    ((span 8 160 0 (q := 1000000) (c := 384547204527) grid035 (by decide +kernel)))))))))))

theorem cover09 : Span 9 4 0 :=
  join (span 9 4 4 (q := 519118) (c := 308229912567) grid036 (by decide +kernel))
    (join (span 9 5 5 (q := 560720) (c := 321139541700) grid037 (by decide +kernel))
      (join (span 9 6 6 (q := 595311) (c := 331208711229) grid038 (by decide +kernel))
        (join (span 9 7 8 (q := 650838) (c := 339309306444) grid039 (by decide +kernel))
          (join (span 9 9 11 (q := 709329) (c := 351574703202) grid040 (by decide +kernel))
            (join (span 9 12 14 (q := 750322) (c := 364020859853) grid041 (by decide +kernel))
              (join (span 9 15 21 (q := 812660) (c := 372438682694) grid042 (by decide +kernel))
                (join (span 9 22 32 (q := 864978) (c := 384403686666) grid043 (by decide +kernel))
                  (join (span 9 33 50 (q := 907254) (c := 393957503173) grid044 (by decide +kernel))
                    (join (span 9 51 99 (q := 949947) (c := 401281880559) grid045 (by decide +kernel))
                      (join (span 9 100 249 (q := 979198) (c := 408312813530) grid046 (by decide +kernel))
                        ((span 9 250 0 (q := 1000000) (c := 412933923842) grid047 (by decide +kernel)))))))))))))

theorem cover10 : Span 10 4 0 :=
  join (span 10 4 4 (q := 494245) (c := 316152813363) grid048 (by decide +kernel))
    (join (span 10 5 5 (q := 535476) (c := 330376996878) grid049 (by decide +kernel))
      (join (span 10 6 6 (q := 570067) (c := 341593184433) grid050 (by decide +kernel))
        (join (span 10 7 7 (q := 599615) (c := 350701355217) grid051 (by decide +kernel))
          (join (span 10 8 9 (q := 648470) (c := 358262802992) grid052 (by decide +kernel))
            (join (span 10 10 11 (q := 685659) (c := 370122465866) grid053 (by decide +kernel))
              (join (span 10 12 14 (q := 728925) (c := 379019812936) grid054 (by decide +kernel))
                (join (span 10 15 17 (q := 761280) (c := 388875283400) grid055 (by decide +kernel))
                  (join (span 10 18 26 (q := 824777) (c := 396065807997) grid056 (by decide +kernel))
                    (join (span 10 27 40 (q := 875547) (c := 409354116173) grid057 (by decide +kernel))
                      (join (span 10 41 63 (q := 915634) (c := 419526451310) grid058 (by decide +kernel))
                        (join (span 10 64 99 (q := 943882) (c := 427183518226) grid059 (by decide +kernel))
                          (join (span 10 100 249 (q := 976595) (c := 432386548757) grid060 (by decide +kernel))
                            ((span 10 250 0 (q := 1000000) (c := 438204294977) grid061 (by decide +kernel)))))))))))))))

theorem cover11 : Span 11 4 0 :=
  join (span 11 4 4 (q := 471804) (c := 322923765565) grid062 (by decide +kernel))
    (join (span 11 5 5 (q := 512532) (c := 338329811210) grid063 (by decide +kernel))
      (join (span 11 6 6 (q := 546973) (c := 350590811550) grid064 (by decide +kernel))
        (join (span 11 7 7 (q := 576597) (c := 360627279283) grid065 (by decide +kernel))
          (join (span 11 8 8 (q := 602414) (c := 369017740223) grid066 (by decide +kernel))
            (join (span 11 9 9 (q := 625149) (c := 376149159449) grid067 (by decide +kernel))
              (join (span 11 10 11 (q := 664032) (c := 382292456466) grid068 (by decide +kernel))
                (join (span 11 12 14 (q := 708670) (c := 392350549668) grid069 (by decide +kernel))
                  (join (span 11 15 17 (q := 742343) (c := 403599418425) grid070 (by decide +kernel))
                    (join (span 11 18 21 (q := 776865) (c := 411883178799) grid071 (by decide +kernel))
                      (join (span 11 22 26 (q := 808752) (c := 420048667204) grid072 (by decide +kernel))
                        (join (span 11 27 40 (q := 863593) (c := 427376957062) grid073 (by decide +kernel))
                          (join (span 11 41 63 (q := 907002) (c := 439414835113) grid074 (by decide +kernel))
                            (join (span 11 64 99 (q := 937885) (c := 448587146054) grid075 (by decide +kernel))
                              (join (span 11 100 199 (q := 967710) (c := 454878035522) grid076 (by decide +kernel))
                                ((span 11 200 0 (q := 1000000) (c := 460760209897) grid077 (by decide +kernel)))))))))))))))))

theorem cover12 : Span 12 4 0 :=
  join (span 12 4 4 (q := 451447) (c := 328779025954) grid078 (by decide +kernel))
    (join (span 12 5 5 (q := 491584) (c := 345251797316) grid079 (by decide +kernel))
      (join (span 12 6 6 (q := 525765) (c := 358466666666) grid080 (by decide +kernel))
        (join (span 12 7 7 (q := 555348) (c := 369359166674) grid081 (by decide +kernel))
          (join (span 12 8 9 (q := 605161) (c := 378520908922) grid082 (by decide +kernel))
            (join (span 12 10 11 (q := 643729) (c := 393127026472) grid083 (by decide +kernel))
              (join (span 12 12 14 (q := 689483) (c := 404291353048) grid084 (by decide +kernel))
                (join (span 12 15 17 (q := 724277) (c := 416885120841) grid085 (by decide +kernel))
                  (join (span 12 18 21 (q := 760236) (c := 426237128983) grid086 (by decide +kernel))
                    (join (span 12 22 26 (q := 793704) (c := 435524561565) grid087 (by decide +kernel))
                      (join (span 12 27 40 (q := 851877) (c := 443921421573) grid088 (by decide +kernel))
                        (join (span 12 41 63 (q := 898456) (c := 457849837883) grid089 (by decide +kernel))
                          (join (span 12 64 99 (q := 931904) (c := 468583587841) grid090 (by decide +kernel))
                            (join (span 12 100 199 (q := 964463) (c := 476010046362) grid091 (by decide +kernel))
                              ((span 12 200 0 (q := 1000000) (c := 483004139993) grid092 (by decide +kernel))))))))))))))))

theorem cover_all (M : ℕ) (hl : 4 ≤ M) (hu : M ≤ 12) : Span M 4 0 := by
  have h : M=4 ∨ M=5 ∨ M=6 ∨ M=7 ∨ M=8 ∨ M=9 ∨ M=10 ∨ M=11 ∨ M=12 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cover04
  · exact cover05
  · exact cover06
  · exact cover07
  · exact cover08
  · exact cover09
  · exact cover10
  · exact cover11
  · exact cover12

end Prophet58.Affine.Grid
