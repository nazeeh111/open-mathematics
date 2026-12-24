import Prophet58.PolarGrid

/-! A two-choice minorant valid below the true separator at N = 160. -/
namespace Prophet58.Polar.Grid

private theorem row158_2 : Good 158 1 1 948322672817 901108662774 :=
  .step 965834 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_3 : Good 158 1 2 899581405466 1711126811804 :=
  .step 971382 (.zero _ _) row158_2 (by decide +kernel)

private theorem row158_4 : Good 158 1 3 853474982432 2437083336907 :=
  .step 974262 (.zero _ _) row158_3 (by decide +kernel)

private theorem row158_5 : Good 158 1 4 809815035888 3085479333540 :=
  .step 976223 (.zero _ _) row158_4 (by decide +kernel)

private theorem row158_6 : Good 158 1 5 768448483864 3662347885309 :=
  .step 977714 (.zero _ _) row158_5 (by decide +kernel)

private theorem row158_7 : Good 158 1 6 729240774337 4173294343550 :=
  .step 978917 (.zero _ _) row158_6 (by decide +kernel)

private theorem row158_8 : Good 158 1 7 692069875426 4623529730307 :=
  .step 979926 (.zero _ _) row158_7 (by decide +kernel)

private theorem row158_9 : Good 158 1 8 656823317008 5017899272504 :=
  .step 980795 (.zero _ _) row158_8 (by decide +kernel)

private theorem row158_10 : Good 158 1 9 623396549285 5360908330475 :=
  .step 981559 (.zero _ _) row158_9 (by decide +kernel)

private theorem row158_11 : Good 158 1 10 591691799278 5656745257796 :=
  .step 982240 (.zero _ _) row158_10 (by decide +kernel)

private theorem row158_12 : Good 158 1 11 561617364438 5909303384134 :=
  .step 982855 (.zero _ _) row158_11 (by decide +kernel)

private theorem row158_13 : Good 158 1 12 533086978589 6122200368297 :=
  .step 983415 (.zero _ _) row158_12 (by decide +kernel)

private theorem row158_14 : Good 158 1 13 506019376396 6298796900513 :=
  .step 983929 (.zero _ _) row158_13 (by decide +kernel)

private theorem row158_15 : Good 158 1 14 480337930535 6442214218075 :=
  .step 984405 (.zero _ _) row158_14 (by decide +kernel)

private theorem row158_16 : Good 158 1 15 455970276245 6555349572065 :=
  .step 984848 (.zero _ _) row158_15 (by decide +kernel)

private theorem row158_17 : Good 158 1 16 432848025487 6640891145117 :=
  .step 985262 (.zero _ _) row158_16 (by decide +kernel)

private theorem row158_18 : Good 158 1 17 410906506454 6701331898750 :=
  .step 985650 (.zero _ _) row158_17 (by decide +kernel)

private theorem row158_19 : Good 158 1 18 390084565814 6738983164581 :=
  .step 986016 (.zero _ _) row158_18 (by decide +kernel)

private theorem row158_20 : Good 158 1 19 370324321826 6755986268429 :=
  .step 986362 (.zero _ _) row158_19 (by decide +kernel)

private theorem row158_21 : Good 158 1 20 351570997136 6754324397070 :=
  .step 986691 (.zero _ _) row158_20 (by decide +kernel)

private theorem row158_22 : Good 158 1 21 333772688897 6735832267365 :=
  .step 987003 (.zero _ _) row158_21 (by decide +kernel)

private theorem row158_23 : Good 158 1 22 316880263386 6702207243455 :=
  .step 987301 (.zero _ _) row158_22 (by decide +kernel)

private theorem row158_24 : Good 158 1 23 300847151689 6655017648054 :=
  .step 987585 (.zero _ _) row158_23 (by decide +kernel)

private theorem row158_25 : Good 158 1 24 285629242587 6595712246640 :=
  .step 987857 (.zero _ _) row158_24 (by decide +kernel)

private theorem row158_26 : Good 158 1 25 271184732269 6525628087733 :=
  .step 988118 (.zero _ _) row158_25 (by decide +kernel)

private theorem row158_27 : Good 158 1 26 257473999600 6445998166393 :=
  .step 988369 (.zero _ _) row158_26 (by decide +kernel)

private theorem row158_28 : Good 158 1 27 244459475967 6357958253417 :=
  .step 988610 (.zero _ _) row158_27 (by decide +kernel)

private theorem row158_29 : Good 158 1 28 232105561172 6262554271870 :=
  .step 988843 (.zero _ _) row158_28 (by decide +kernel)

private theorem row158_30 : Good 158 1 29 220378492817 6160747882182 :=
  .step 989068 (.zero _ _) row158_29 (by decide +kernel)

private theorem row158_31 : Good 158 1 30 209246239612 6053422039752 :=
  .step 989284 (.zero _ _) row158_30 (by decide +kernel)

private theorem row158_32 : Good 158 1 31 198678453730 5941387758829 :=
  .step 989494 (.zero _ _) row158_31 (by decide +kernel)

private theorem row158_33 : Good 158 1 32 188646338201 5825387940352 :=
  .step 989697 (.zero _ _) row158_32 (by decide +kernel)

private theorem row158_34 : Good 158 1 1 948318004281 901101226285 :=
  .step 965742 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_35 : Good 158 1 2 899575168088 1711110932909 :=
  .step 971344 (.zero _ _) row158_34 (by decide +kernel)

private theorem row158_36 : Good 158 1 3 853467987147 2437058853639 :=
  .step 974238 (.zero _ _) row158_35 (by decide +kernel)

private theorem row158_37 : Good 158 1 4 809807677041 3085446547215 :=
  .step 976206 (.zero _ _) row158_36 (by decide +kernel)

private theorem row158_38 : Good 158 1 5 768440938840 3662307052479 :=
  .step 977700 (.zero _ _) row158_37 (by decide +kernel)

private theorem row158_39 : Good 158 1 6 729233196180 4173246074571 :=
  .step 978906 (.zero _ _) row158_38 (by decide +kernel)

private theorem row158_40 : Good 158 1 7 692062359554 4623474653281 :=
  .step 979917 (.zero _ _) row158_39 (by decide +kernel)

private theorem row158_41 : Good 158 1 8 656815911062 5017837894652 :=
  .step 980787 (.zero _ _) row158_40 (by decide +kernel)

private theorem row158_42 : Good 158 1 9 623389293988 5360841232544 :=
  .step 981552 (.zero _ _) row158_41 (by decide +kernel)

private theorem row158_43 : Good 158 1 10 591684698518 5656672762718 :=
  .step 982233 (.zero _ _) row158_42 (by decide +kernel)

private theorem row158_44 : Good 158 1 11 561610450333 5909226141772 :=
  .step 982849 (.zero _ _) row158_43 (by decide +kernel)

private theorem row158_45 : Good 158 1 12 533080250498 6122118724652 :=
  .step 983409 (.zero _ _) row158_44 (by decide +kernel)

private theorem row158_46 : Good 158 1 13 506012859362 6298711536728 :=
  .step 983924 (.zero _ _) row158_45 (by decide +kernel)

private theorem row158_47 : Good 158 1 14 480331645197 6442125826248 :=
  .step 984401 (.zero _ _) row158_46 (by decide +kernel)

private theorem row158_48 : Good 158 1 15 455964215815 6555258492583 :=
  .step 984844 (.zero _ _) row158_47 (by decide +kernel)

private theorem row158_49 : Good 158 1 16 432842183270 6640797700843 :=
  .step 985258 (.zero _ _) row158_48 (by decide +kernel)

private theorem row158_50 : Good 158 1 17 410900875856 6701236395588 :=
  .step 985646 (.zero _ _) row158_49 (by decide +kernel)

private theorem row158_51 : Good 158 1 18 390079160395 6738886251014 :=
  .step 986013 (.zero _ _) row158_50 (by decide +kernel)

private theorem row158_52 : Good 158 1 19 370319133170 6755888217671 :=
  .step 986359 (.zero _ _) row158_51 (by decide +kernel)

private theorem row158_53 : Good 158 1 20 351566017104 6754225463773 :=
  .step 986688 (.zero _ _) row158_52 (by decide +kernel)

private theorem row158_54 : Good 158 1 21 333767909621 6735732688805 :=
  .step 987000 (.zero _ _) row158_53 (by decide +kernel)

private theorem row158_55 : Good 158 1 22 316875677261 6702107240132 :=
  .step 987298 (.zero _ _) row158_54 (by decide +kernel)

private theorem row158_56 : Good 158 1 23 300842751367 6654917424744 :=
  .step 987582 (.zero _ _) row158_55 (by decide +kernel)

private theorem row158_57 : Good 158 1 24 285625020972 6595611993046 :=
  .step 987854 (.zero _ _) row158_56 (by decide +kernel)

private theorem row158_58 : Good 158 1 25 271180696387 6525528322261 :=
  .step 988116 (.zero _ _) row158_57 (by decide +kernel)

private theorem row158_59 : Good 158 1 26 257470141426 6445899041655 :=
  .step 988367 (.zero _ _) row158_58 (by decide +kernel)

private theorem row158_60 : Good 158 1 27 244455787814 6357859908056 :=
  .step 988608 (.zero _ _) row158_59 (by decide +kernel)

private theorem row158_61 : Good 158 1 28 232102035679 6262456831317 :=
  .step 988841 (.zero _ _) row158_60 (by decide +kernel)

private theorem row158_62 : Good 158 1 29 220375111676 6160651137510 :=
  .step 989065 (.zero _ _) row158_61 (by decide +kernel)

private theorem row158_63 : Good 158 1 30 209243007898 6053326420689 :=
  .step 989282 (.zero _ _) row158_62 (by decide +kernel)

private theorem row158_64 : Good 158 1 31 198675364950 5941293356575 :=
  .step 989492 (.zero _ _) row158_63 (by decide +kernel)

private theorem row158_65 : Good 158 1 1 948313182624 901093592930 :=
  .step 965647 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_66 : Good 158 1 2 899568785344 1711094746413 :=
  .step 971306 (.zero _ _) row158_65 (by decide +kernel)

private theorem row158_67 : Good 158 1 3 853460853912 2437033957564 :=
  .step 974214 (.zero _ _) row158_66 (by decide +kernel)

private theorem row158_68 : Good 158 1 4 809800187290 3085413251120 :=
  .step 976189 (.zero _ _) row158_67 (by decide +kernel)

private theorem row158_69 : Good 158 1 5 768433309743 3662265839511 :=
  .step 977687 (.zero _ _) row158_68 (by decide +kernel)

private theorem row158_70 : Good 158 1 6 729225500229 4173197130998 :=
  .step 978894 (.zero _ _) row158_69 (by decide +kernel)

private theorem row158_71 : Good 158 1 7 692054695894 4623418568665 :=
  .step 979907 (.zero _ _) row158_70 (by decide +kernel)

private theorem row158_72 : Good 158 1 8 656808364856 5017775428599 :=
  .step 980779 (.zero _ _) row158_71 (by decide +kernel)

private theorem row158_73 : Good 158 1 9 623381873250 5360772677681 :=
  .step 981544 (.zero _ _) row158_72 (by decide +kernel)

private theorem row158_74 : Good 158 1 10 591677471369 5656599048479 :=
  .step 982227 (.zero _ _) row158_73 (by decide +kernel)

private theorem row158_75 : Good 158 1 11 561603416265 5909147628585 :=
  .step 982843 (.zero _ _) row158_74 (by decide +kernel)

private theorem row158_76 : Good 158 1 12 533073436078 6122036100678 :=
  .step 983404 (.zero _ _) row158_75 (by decide +kernel)

private theorem row158_77 : Good 158 1 13 506006260384 6298625164759 :=
  .step 983919 (.zero _ _) row158_76 (by decide +kernel)

private theorem row158_78 : Good 158 1 14 480325257311 6442036055357 :=
  .step 984396 (.zero _ _) row158_77 (by decide +kernel)

private theorem row158_79 : Good 158 1 15 455958034554 6555165658303 :=
  .step 984839 (.zero _ _) row158_78 (by decide +kernel)

private theorem row158_80 : Good 158 1 16 432836226351 6640702480873 :=
  .step 985254 (.zero _ _) row158_79 (by decide +kernel)

private theorem row158_81 : Good 158 1 17 410895157504 6701139460521 :=
  .step 985643 (.zero _ _) row158_80 (by decide +kernel)

private theorem row158_82 : Good 158 1 18 390073651624 6738787538908 :=
  .step 986009 (.zero _ _) row158_81 (by decide +kernel)

private theorem row158_83 : Good 158 1 19 370313846399 6755788365039 :=
  .step 986356 (.zero _ _) row158_82 (by decide +kernel)

private theorem row158_84 : Good 158 1 20 351560925883 6754124371957 :=
  .step 986684 (.zero _ _) row158_83 (by decide +kernel)

private theorem row158_85 : Good 158 1 21 333763024786 6735630959207 :=
  .step 986997 (.zero _ _) row158_84 (by decide +kernel)

private theorem row158_86 : Good 158 1 22 316870990920 6702005097956 :=
  .step 987295 (.zero _ _) row158_85 (by decide +kernel)

private theorem row158_87 : Good 158 1 23 300838255902 6654815078977 :=
  .step 987579 (.zero _ _) row158_86 (by decide +kernel)

private theorem row158_88 : Good 158 1 24 285620723654 6595509984237 :=
  .step 987852 (.zero _ _) row158_87 (by decide +kernel)

private theorem row158_89 : Good 158 1 25 271176574753 6525426477841 :=
  .step 988113 (.zero _ _) row158_88 (by decide +kernel)

private theorem row158_90 : Good 158 1 26 257466188665 6445797525946 :=
  .step 988364 (.zero _ _) row158_89 (by decide +kernel)

private theorem row158_91 : Good 158 1 27 244452009856 6357759205438 :=
  .step 988606 (.zero _ _) row158_90 (by decide +kernel)

private theorem row158_92 : Good 158 1 28 232098413058 6262356742184 :=
  .step 988838 (.zero _ _) row158_91 (by decide +kernel)

private theorem row158_93 : Good 158 1 29 220371649573 6160552110644 :=
  .step 989063 (.zero _ _) row158_92 (by decide +kernel)

private theorem row158_94 : Good 158 1 30 209239699312 6053228560018 :=
  .step 989280 (.zero _ _) row158_93 (by decide +kernel)

private theorem row158_95 : Good 158 1 1 948308156993 901085686739 :=
  .step 965548 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_96 : Good 158 1 2 899562161386 1711078014160 :=
  .step 971267 (.zero _ _) row158_95 (by decide +kernel)

private theorem row158_97 : Good 158 1 3 853453491792 2437008335933 :=
  .step 974190 (.zero _ _) row158_96 (by decide +kernel)

private theorem row158_98 : Good 158 1 4 809792437912 3085378878014 :=
  .step 976171 (.zero _ _) row158_97 (by decide +kernel)

private theorem row158_99 : Good 158 1 5 768425394129 3662223157518 :=
  .step 977673 (.zero _ _) row158_98 (by decide +kernel)

private theorem row158_100 : Good 158 1 6 729217570389 4173146778982 :=
  .step 978883 (.zero _ _) row158_99 (by decide +kernel)

private theorem row158_101 : Good 158 1 7 692046810268 4623360938399 :=
  .step 979897 (.zero _ _) row158_100 (by decide +kernel)

private theorem row158_102 : Good 158 1 8 656800573885 5017711014305 :=
  .step 980770 (.zero _ _) row158_101 (by decide +kernel)

private theorem row158_103 : Good 158 1 9 623374252528 5360702351556 :=
  .step 981537 (.zero _ _) row158_102 (by decide +kernel)

private theorem row158_104 : Good 158 1 10 591670023773 5656523160271 :=
  .step 982220 (.zero _ _) row158_103 (by decide +kernel)

private theorem row158_105 : Good 158 1 11 561596143914 5909066528654 :=
  .step 982836 (.zero _ _) row158_104 (by decide +kernel)

private theorem row158_106 : Good 158 1 12 533066367944 6121950471385 :=
  .step 983398 (.zero _ _) row158_105 (by decide +kernel)

private theorem row158_107 : Good 158 1 13 505999420577 6298535709302 :=
  .step 983914 (.zero _ _) row158_106 (by decide +kernel)

private theorem row158_108 : Good 158 1 14 480318640821 6441943138340 :=
  .step 984391 (.zero _ _) row158_107 (by decide +kernel)

private theorem row158_109 : Good 158 1 15 455951659775 6555069981791 :=
  .step 984835 (.zero _ _) row158_108 (by decide +kernel)

private theorem row158_110 : Good 158 1 16 432830063452 6640604030485 :=
  .step 985249 (.zero _ _) row158_109 (by decide +kernel)

private theorem row158_111 : Good 158 1 17 410889222483 6701038912345 :=
  .step 985639 (.zero _ _) row158_110 (by decide +kernel)

private theorem row158_112 : Good 158 1 18 390067937165 6738685198720 :=
  .step 986005 (.zero _ _) row158_111 (by decide +kernel)

private theorem row158_113 : Good 158 1 19 370308345343 6755684520673 :=
  .step 986352 (.zero _ _) row158_112 (by decide +kernel)

private theorem row158_114 : Good 158 1 20 351555649274 6754019652373 :=
  .step 986681 (.zero _ _) row158_113 (by decide +kernel)

private theorem row158_115 : Good 158 1 21 333757963949 6735525615415 :=
  .step 986994 (.zero _ _) row158_114 (by decide +kernel)

private theorem row158_116 : Good 158 1 22 316866137487 6701899362948 :=
  .step 987292 (.zero _ _) row158_115 (by decide +kernel)

private theorem row158_117 : Good 158 1 23 300833601800 6654709168708 :=
  .step 987576 (.zero _ _) row158_116 (by decide +kernel)

private theorem row158_118 : Good 158 1 24 285616261098 6595404098215 :=
  .step 987849 (.zero _ _) row158_117 (by decide +kernel)

private theorem row158_119 : Good 158 1 25 271172296238 6525320800330 :=
  .step 988110 (.zero _ _) row158_118 (by decide +kernel)

private theorem row158_120 : Good 158 1 26 257462086956 6445692226608 :=
  .step 988361 (.zero _ _) row158_119 (by decide +kernel)

private theorem row158_121 : Good 158 1 27 244448077980 6357654440095 :=
  .step 988603 (.zero _ _) row158_120 (by decide +kernel)

private theorem row158_122 : Good 158 1 28 232094656159 6262252981371 :=
  .step 988836 (.zero _ _) row158_121 (by decide +kernel)

private theorem row158_123 : Good 158 1 29 220368059977 6160449473646 :=
  .step 989061 (.zero _ _) row158_122 (by decide +kernel)

private theorem row158_124 : Good 158 1 1 948302978048 901077591982 :=
  .step 965446 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_125 : Good 158 1 2 899555344262 1711060863176 :=
  .step 971227 (.zero _ _) row158_124 (by decide +kernel)

private theorem row158_126 : Good 158 1 3 853445856560 2436981841516 :=
  .step 974164 (.zero _ _) row158_125 (by decide +kernel)

private theorem row158_127 : Good 158 1 4 809784386940 3085343249373 :=
  .step 976152 (.zero _ _) row158_126 (by decide +kernel)

private theorem row158_128 : Good 158 1 5 768417152171 3662178800200 :=
  .step 977658 (.zero _ _) row158_127 (by decide +kernel)

private theorem row158_129 : Good 158 1 6 729209292845 4173094303872 :=
  .step 978871 (.zero _ _) row158_128 (by decide +kernel)

private theorem row158_130 : Good 158 1 7 692038594662 4623300980726 :=
  .step 979887 (.zero _ _) row158_129 (by decide +kernel)

private theorem row158_131 : Good 158 1 8 656792469741 5017644093984 :=
  .step 980761 (.zero _ _) row158_130 (by decide +kernel)

private theorem row158_132 : Good 158 1 9 623366302251 5360629065859 :=
  .step 981529 (.zero _ _) row158_131 (by decide +kernel)

private theorem row158_133 : Good 158 1 10 591662263386 5656444164635 :=
  .step 982213 (.zero _ _) row158_132 (by decide +kernel)

private theorem row158_134 : Good 158 1 11 561588603717 5908982519409 :=
  .step 982830 (.zero _ _) row158_133 (by decide +kernel)

private theorem row158_135 : Good 158 1 12 533059045574 6121861837605 :=
  .step 983392 (.zero _ _) row158_134 (by decide +kernel)

private theorem row158_136 : Good 158 1 13 505992339445 6298443170676 :=
  .step 983909 (.zero _ _) row158_135 (by decide +kernel)

private theorem row158_137 : Good 158 1 14 480311795256 6441847075051 :=
  .step 984386 (.zero _ _) row158_136 (by decide +kernel)

private theorem row158_138 : Good 158 1 15 455945044058 6554970757468 :=
  .step 984830 (.zero _ _) row158_137 (by decide +kernel)

private theorem row158_139 : Good 158 1 16 432823694112 6640502348161 :=
  .step 985245 (.zero _ _) row158_138 (by decide +kernel)

private theorem row158_140 : Good 158 1 17 410883070355 6700934749857 :=
  .step 985634 (.zero _ _) row158_139 (by decide +kernel)

private theorem row158_141 : Good 158 1 18 390062016602 6738579228909 :=
  .step 986001 (.zero _ _) row158_140 (by decide +kernel)

private theorem row158_142 : Good 158 1 19 370302648624 6755577042059 :=
  .step 986348 (.zero _ _) row158_141 (by decide +kernel)

private theorem row158_143 : Good 158 1 20 351550168869 6753910945363 :=
  .step 986677 (.zero _ _) row158_142 (by decide +kernel)

private theorem row158_144 : Good 158 1 21 333752692516 6735415942951 :=
  .step 986990 (.zero _ _) row158_143 (by decide +kernel)

private theorem row158_145 : Good 158 1 22 316861067874 6701788971315 :=
  .step 987288 (.zero _ _) row158_144 (by decide +kernel)

private theorem row158_146 : Good 158 1 23 300828742457 6654598638735 :=
  .step 987573 (.zero _ _) row158_145 (by decide +kernel)

private theorem row158_147 : Good 158 1 24 285611603684 6595293637435 :=
  .step 987846 (.zero _ _) row158_146 (by decide +kernel)

private theorem row158_148 : Good 158 1 25 271167846598 6525210942701 :=
  .step 988108 (.zero _ _) row158_147 (by decide +kernel)

private theorem row158_149 : Good 158 1 26 257457835945 6445583138892 :=
  .step 988359 (.zero _ _) row158_148 (by decide +kernel)

private theorem row158_150 : Good 158 1 27 244444016850 6357546273267 :=
  .step 988601 (.zero _ _) row158_149 (by decide +kernel)

private theorem row158_151 : Good 158 1 28 232090776540 6262145871730 :=
  .step 988834 (.zero _ _) row158_150 (by decide +kernel)

private theorem row158_152 : Good 158 1 1 948297594907 901069233732 :=
  .step 965340 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_153 : Good 158 1 2 899548238080 1711043058654 :=
  .step 971185 (.zero _ _) row158_152 (by decide +kernel)

private theorem row158_154 : Good 158 1 3 853437991954 2436954632846 :=
  .step 974139 (.zero _ _) row158_153 (by decide +kernel)

private theorem row158_155 : Good 158 1 4 809776160756 3085306930873 :=
  .step 976134 (.zero _ _) row158_154 (by decide +kernel)

private theorem row158_156 : Good 158 1 5 768408743947 3662133635760 :=
  .step 977643 (.zero _ _) row158_155 (by decide +kernel)

private theorem row158_157 : Good 158 1 6 729200857519 4173040916579 :=
  .step 978859 (.zero _ _) row158_156 (by decide +kernel)

private theorem row158_158 : Good 158 1 7 692030229319 4623240017609 :=
  .step 979877 (.zero _ _) row158_157 (by decide +kernel)

private theorem row158_159 : Good 158 1 8 656784223488 5017576086414 :=
  .step 980752 (.zero _ _) row158_158 (by decide +kernel)

private theorem row158_160 : Good 158 1 9 623358217100 5360554621554 :=
  .step 981521 (.zero _ _) row158_159 (by decide +kernel)

private theorem row158_161 : Good 158 1 10 591654374986 5656363948577 :=
  .step 982206 (.zero _ _) row158_160 (by decide +kernel)

private theorem row158_162 : Good 158 1 11 561580942016 5908897236672 :=
  .step 982824 (.zero _ _) row158_161 (by decide +kernel)

private theorem row158_163 : Good 158 1 12 533051607875 6121771885833 :=
  .step 983386 (.zero _ _) row158_162 (by decide +kernel)

private theorem row158_164 : Good 158 1 13 505985122730 6298348935986 :=
  .step 983903 (.zero _ _) row158_163 (by decide +kernel)

private theorem row158_165 : Good 158 1 14 480304820992 6441749279023 :=
  .step 984381 (.zero _ _) row158_164 (by decide +kernel)

private theorem row158_166 : Good 158 1 15 455938306173 6554869771783 :=
  .step 984825 (.zero _ _) row158_165 (by decide +kernel)

private theorem row158_167 : Good 158 1 16 432817208802 6640398882696 :=
  .step 985241 (.zero _ _) row158_166 (by decide +kernel)

private theorem row158_168 : Good 158 1 17 410876829270 6700829147028 :=
  .step 985630 (.zero _ _) row158_167 (by decide +kernel)

private theorem row158_169 : Good 158 1 18 390056031638 6738472169473 :=
  .step 985998 (.zero _ _) row158_168 (by decide +kernel)

private theorem row158_170 : Good 158 1 19 370296909787 6755468829267 :=
  .step 986345 (.zero _ _) row158_169 (by decide +kernel)

private theorem row158_171 : Good 158 1 20 351544666523 6753801861148 :=
  .step 986674 (.zero _ _) row158_170 (by decide +kernel)

private theorem row158_172 : Good 158 1 21 333747417373 6735306248994 :=
  .step 986987 (.zero _ _) row158_171 (by decide +kernel)

private theorem row158_173 : Good 158 1 22 316856010983 6701678910191 :=
  .step 987285 (.zero _ _) row158_172 (by decide +kernel)

private theorem row158_174 : Good 158 1 23 300823895194 6654488434815 :=
  .step 987570 (.zero _ _) row158_173 (by decide +kernel)

private theorem row158_175 : Good 158 1 24 285606957741 6595183497893 :=
  .step 987843 (.zero _ _) row158_174 (by decide +kernel)

private theorem row158_176 : Good 158 1 25 271163393972 6525101058449 :=
  .step 988105 (.zero _ _) row158_175 (by decide +kernel)

private theorem row158_177 : Good 158 1 26 257453568930 6445473685622 :=
  .step 988356 (.zero _ _) row158_176 (by decide +kernel)

private theorem row158_178 : Good 158 1 27 244439928026 6357437412108 :=
  .step 988598 (.zero _ _) row158_177 (by decide +kernel)

private theorem row158_179 : Good 158 1 1 948291956643 901060539148 :=
  .step 965229 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_180 : Good 158 1 2 899540842131 1711024606859 :=
  .step 971142 (.zero _ _) row158_179 (by decide +kernel)

private theorem row158_181 : Good 158 1 3 853429762578 2436926249807 :=
  .step 974112 (.zero _ _) row158_180 (by decide +kernel)

private theorem row158_182 : Good 158 1 4 809767503566 3085268801743 :=
  .step 976114 (.zero _ _) row158_181 (by decide +kernel)

private theorem row158_183 : Good 158 1 5 768399926730 3662086368515 :=
  .step 977628 (.zero _ _) row158_182 (by decide +kernel)

private theorem row158_184 : Good 158 1 6 729191996056 4172984926999 :=
  .step 978846 (.zero _ _) row158_183 (by decide +kernel)

private theorem row158_185 : Good 158 1 7 692021423561 4623175939181 :=
  .step 979866 (.zero _ _) row158_184 (by decide +kernel)

private theorem row158_186 : Good 158 1 8 656775559254 5017504724489 :=
  .step 980743 (.zero _ _) row158_185 (by decide +kernel)

private theorem row158_187 : Good 158 1 9 623349735243 5360476615450 :=
  .step 981513 (.zero _ _) row158_186 (by decide +kernel)

private theorem row158_188 : Good 158 1 10 591646079424 5656279681192 :=
  .step 982198 (.zero _ _) row158_187 (by decide +kernel)

private theorem row158_189 : Good 158 1 11 561572864808 5908807415661 :=
  .step 982817 (.zero _ _) row158_188 (by decide +kernel)

private theorem row158_190 : Good 158 1 12 533043775780 6121677248407 :=
  .step 983380 (.zero _ _) row158_189 (by decide +kernel)

private theorem row158_191 : Good 158 1 13 505977557760 6298250235208 :=
  .step 983898 (.zero _ _) row158_190 (by decide +kernel)

private theorem row158_192 : Good 158 1 14 480297516150 6441646926095 :=
  .step 984376 (.zero _ _) row158_191 (by decide +kernel)

private theorem row158_193 : Good 158 1 15 455931277969 6554764510488 :=
  .step 984821 (.zero _ _) row158_192 (by decide +kernel)

private theorem row158_194 : Good 158 1 16 432810425619 6640290738069 :=
  .step 985236 (.zero _ _) row158_193 (by decide +kernel)

private theorem row158_195 : Good 158 1 17 410870305414 6700718829801 :=
  .step 985626 (.zero _ _) row158_194 (by decide +kernel)

private theorem row158_196 : Good 158 1 18 390049758188 6738360017071 :=
  .step 985994 (.zero _ _) row158_195 (by decide +kernel)

private theorem row158_197 : Good 158 1 19 370290878062 6755355158589 :=
  .step 986341 (.zero _ _) row158_196 (by decide +kernel)

private theorem row158_198 : Good 158 1 20 351538868080 6753686969194 :=
  .step 986670 (.zero _ _) row158_197 (by decide +kernel)

private theorem row158_199 : Good 158 1 21 333741844006 6735190413649 :=
  .step 986983 (.zero _ _) row158_198 (by decide +kernel)

private theorem row158_200 : Good 158 1 22 316850670963 6701562744390 :=
  .step 987282 (.zero _ _) row158_199 (by decide +kernel)

private theorem row158_201 : Good 158 1 23 300818779129 6654372174715 :=
  .step 987567 (.zero _ _) row158_200 (by decide +kernel)

private theorem row158_202 : Good 158 1 24 285602056593 6595067361171 :=
  .step 987840 (.zero _ _) row158_201 (by decide +kernel)

private theorem row158_203 : Good 158 1 25 271158699048 6524985245342 :=
  .step 988102 (.zero _ _) row158_202 (by decide +kernel)

private theorem row158_204 : Good 158 1 26 257449071869 6445358380063 :=
  .step 988353 (.zero _ _) row158_203 (by decide +kernel)

private theorem row158_205 : Good 158 1 1 948286113901 901051592621 :=
  .step 965114 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_206 : Good 158 1 2 899533204446 1711005634995 :=
  .step 971098 (.zero _ _) row158_205 (by decide +kernel)

private theorem row158_207 : Good 158 1 3 853421303814 2436897167727 :=
  .step 974085 (.zero _ _) row158_206 (by decide +kernel)

private theorem row158_208 : Good 158 1 4 809758671151 3085229997148 :=
  .step 976095 (.zero _ _) row158_207 (by decide +kernel)

private theorem row158_209 : Good 158 1 5 768390943234 3662038307784 :=
  .step 977613 (.zero _ _) row158_208 (by decide +kernel)

private theorem row158_210 : Good 158 1 6 729183014809 4172928278525 :=
  .step 978834 (.zero _ _) row158_209 (by decide +kernel)

private theorem row158_211 : Good 158 1 7 692012504127 4623111131025 :=
  .step 979855 (.zero _ _) row158_210 (by decide +kernel)

private theorem row158_212 : Good 158 1 8 656766787136 5017432569837 :=
  .step 980734 (.zero _ _) row158_211 (by decide +kernel)

private theorem row158_213 : Good 158 1 9 623341118673 5360397464739 :=
  .step 981504 (.zero _ _) row158_212 (by decide +kernel)

private theorem row158_214 : Good 158 1 10 591637686639 5656194518195 :=
  .step 982191 (.zero _ _) row158_213 (by decide +kernel)

private theorem row158_215 : Good 158 1 11 561564695322 5908716658205 :=
  .step 982810 (.zero _ _) row158_214 (by decide +kernel)

private theorem row158_216 : Good 158 1 12 533035856099 6121581639641 :=
  .step 983374 (.zero _ _) row158_215 (by decide +kernel)

private theorem row158_217 : Good 158 1 13 505969883542 6298150193368 :=
  .step 983892 (.zero _ _) row158_216 (by decide +kernel)

private theorem row158_218 : Good 158 1 14 480290107607 6441543201536 :=
  .step 984371 (.zero _ _) row158_217 (by decide +kernel)

private theorem row158_219 : Good 158 1 15 455924127841 6554657501643 :=
  .step 984816 (.zero _ _) row158_218 (by decide +kernel)

private theorem row158_220 : Good 158 1 16 432803526698 6640180824132 :=
  .step 985231 (.zero _ _) row158_219 (by decide +kernel)

private theorem row158_221 : Good 158 1 17 410863671689 6700606727684 :=
  .step 985622 (.zero _ _) row158_220 (by decide +kernel)

private theorem row158_222 : Good 158 1 18 390043360392 6738245712229 :=
  .step 985989 (.zero _ _) row158_221 (by decide +kernel)

private theorem row158_223 : Good 158 1 19 370284728291 6755239331173 :=
  .step 986337 (.zero _ _) row158_222 (by decide +kernel)

private theorem row158_224 : Good 158 1 20 351532975613 6753570279301 :=
  .step 986667 (.zero _ _) row158_223 (by decide +kernel)

private theorem row158_225 : Good 158 1 21 333736198496 6735073141280 :=
  .step 986980 (.zero _ _) row158_224 (by decide +kernel)

private theorem row158_226 : Good 158 1 22 316845262453 6701445148407 :=
  .step 987279 (.zero _ _) row158_225 (by decide +kernel)

private theorem row158_227 : Good 158 1 23 300813598040 6654254494224 :=
  .step 987564 (.zero _ _) row158_226 (by decide +kernel)

private theorem row158_228 : Good 158 1 24 285597093712 6594949816486 :=
  .step 987837 (.zero _ _) row158_227 (by decide +kernel)

private theorem row158_229 : Good 158 1 25 271153945515 6524868039047 :=
  .step 988099 (.zero _ _) row158_228 (by decide +kernel)

private theorem row158_230 : Good 158 1 1 948280015718 901042322459 :=
  .step 964994 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_231 : Good 158 1 2 899525276672 1710986030388 :=
  .step 971053 (.zero _ _) row158_230 (by decide +kernel)

private theorem row158_232 : Good 158 1 3 853412524874 2436867082213 :=
  .step 974057 (.zero _ _) row158_231 (by decide +kernel)

private theorem row158_233 : Good 158 1 4 809749450038 3085189587248 :=
  .step 976074 (.zero _ _) row158_232 (by decide +kernel)

private theorem row158_234 : Good 158 1 5 768381550740 3661988163315 :=
  .step 977597 (.zero _ _) row158_233 (by decide +kernel)

private theorem row158_235 : Good 158 1 6 729173607423 4172869046679 :=
  .step 978821 (.zero _ _) row158_234 (by decide +kernel)

private theorem row158_236 : Good 158 1 7 692003180278 4623043488084 :=
  .step 979844 (.zero _ _) row158_235 (by decide +kernel)

private theorem row158_237 : Good 158 1 8 656757597095 5017357079861 :=
  .step 980724 (.zero _ _) row158_236 (by decide +kernel)

private theorem row158_238 : Good 158 1 9 623332137775 5360315067440 :=
  .step 981496 (.zero _ _) row158_237 (by decide +kernel)

private theorem row158_239 : Good 158 1 10 591628917423 5656105633286 :=
  .step 982183 (.zero _ _) row158_238 (by decide +kernel)

private theorem row158_240 : Good 158 1 11 561556168542 5908622026684 :=
  .step 982803 (.zero _ _) row158_239 (by decide +kernel)

private theorem row158_241 : Good 158 1 12 533027597277 6121482028912 :=
  .step 983368 (.zero _ _) row158_240 (by decide +kernel)

private theorem row158_242 : Good 158 1 13 505961887406 6298046044442 :=
  .step 983886 (.zero _ _) row158_241 (by decide +kernel)

private theorem row158_243 : Good 158 1 14 480282368724 6441434938686 :=
  .step 984365 (.zero _ _) row158_242 (by decide +kernel)

private theorem row158_244 : Good 158 1 15 455916664135 6554545883458 :=
  .step 984811 (.zero _ _) row158_243 (by decide +kernel)

private theorem row158_245 : Good 158 1 16 432796352380 6640066602996 :=
  .step 985227 (.zero _ _) row158_244 (by decide +kernel)

private theorem row158_246 : Good 158 1 17 410856755398 6700489928167 :=
  .step 985617 (.zero _ _) row158_245 (by decide +kernel)

private theorem row158_247 : Good 158 1 18 390036714397 6738127047727 :=
  .step 985985 (.zero _ _) row158_246 (by decide +kernel)

private theorem row158_248 : Good 158 1 19 370278342897 6755119137785 :=
  .step 986333 (.zero _ _) row158_247 (by decide +kernel)

private theorem row158_249 : Good 158 1 20 351526841415 6753448871356 :=
  .step 986663 (.zero _ _) row158_248 (by decide +kernel)

private theorem row158_250 : Good 158 1 21 333730306375 6734950812480 :=
  .step 986976 (.zero _ _) row158_249 (by decide +kernel)

private theorem row158_251 : Good 158 1 22 316839603572 6701322172440 :=
  .step 987275 (.zero _ _) row158_250 (by decide +kernel)

private theorem row158_252 : Good 158 1 23 300808179250 6654131475779 :=
  .step 987561 (.zero _ _) row158_251 (by decide +kernel)

private theorem row158_253 : Good 158 1 24 285591905156 6594826985209 :=
  .step 987834 (.zero _ _) row158_252 (by decide +kernel)

private theorem row158_254 : Good 158 1 1 948273661915 901032735624 :=
  .step 964869 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_255 : Good 158 1 2 899517058630 1710965800888 :=
  .step 971007 (.zero _ _) row158_254 (by decide +kernel)

private theorem row158_256 : Good 158 1 3 853403425584 2436836001998 :=
  .step 974028 (.zero _ _) row158_255 (by decide +kernel)

private theorem row158_257 : Good 158 1 4 809739967393 3085148138863 :=
  .step 976054 (.zero _ _) row158_256 (by decide +kernel)

private theorem row158_258 : Good 158 1 5 768371910070 3661936803423 :=
  .step 977581 (.zero _ _) row158_257 (by decide +kernel)

private theorem row158_259 : Good 158 1 6 729163926510 4172808202870 :=
  .step 978807 (.zero _ _) row158_258 (by decide +kernel)

private theorem row158_260 : Good 158 1 7 691993596848 4622974071081 :=
  .step 979833 (.zero _ _) row158_259 (by decide +kernel)

private theorem row158_261 : Good 158 1 8 656748160698 5017279673915 :=
  .step 980714 (.zero _ _) row158_260 (by decide +kernel)

private theorem row158_262 : Good 158 1 9 623322890741 5360230333975 :=
  .step 981487 (.zero _ _) row158_261 (by decide +kernel)

private theorem row158_263 : Good 158 1 10 591619926246 5656014601232 :=
  .step 982176 (.zero _ _) row158_262 (by decide +kernel)

private theorem row158_264 : Good 158 1 11 561547431087 5908525156896 :=
  .step 982796 (.zero _ _) row158_263 (by decide +kernel)

private theorem row158_265 : Good 158 1 12 533019110949 6121379771284 :=
  .step 983361 (.zero _ _) row158_264 (by decide +kernel)

private theorem row158_266 : Good 158 1 13 505953675320 6297939176825 :=
  .step 983880 (.zero _ _) row158_265 (by decide +kernel)

private theorem row158_267 : Good 158 1 14 480274449618 6441324245374 :=
  .step 984360 (.zero _ _) row158_266 (by decide +kernel)

private theorem row158_268 : Good 158 1 15 455909005865 6554431443562 :=
  .step 984805 (.zero _ _) row158_267 (by decide +kernel)

private theorem row158_269 : Good 158 1 16 432788971091 6639949171459 :=
  .step 985222 (.zero _ _) row158_268 (by decide +kernel)

private theorem row158_270 : Good 158 1 17 410849663762 6700370248974 :=
  .step 985613 (.zero _ _) row158_269 (by decide +kernel)

private theorem row158_271 : Good 158 1 18 390029901945 6738005489395 :=
  .step 985981 (.zero _ _) row158_270 (by decide +kernel)

private theorem row158_272 : Good 158 1 19 370271799479 6754996045132 :=
  .step 986329 (.zero _ _) row158_271 (by decide +kernel)

private theorem row158_273 : Good 158 1 20 351520557197 6753324566587 :=
  .step 986659 (.zero _ _) row158_272 (by decide +kernel)

private theorem row158_274 : Good 158 1 21 333724288950 6734825951486 :=
  .step 986973 (.zero _ _) row158_273 (by decide +kernel)

private theorem row158_275 : Good 158 1 22 316833841973 6701197030661 :=
  .step 987272 (.zero _ _) row158_274 (by decide +kernel)

private theorem row158_276 : Good 158 1 23 300802647529 6654005957372 :=
  .step 987557 (.zero _ _) row158_275 (by decide +kernel)

private theorem row158_277 : Good 158 1 1 948267001455 901022763267 :=
  .step 964738 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_278 : Good 158 1 2 899508406626 1710944603618 :=
  .step 970958 (.zero _ _) row158_277 (by decide +kernel)

private theorem row158_279 : Good 158 1 3 853393914531 2436803625844 :=
  .step 973999 (.zero _ _) row158_278 (by decide +kernel)

private theorem row158_280 : Good 158 1 4 809730009144 3085104727448 :=
  .step 976032 (.zero _ _) row158_279 (by decide +kernel)

private theorem row158_281 : Good 158 1 5 768361777933 3661882943267 :=
  .step 977564 (.zero _ _) row158_280 (by decide +kernel)

private theorem row158_282 : Good 158 1 6 729153779208 4172744546335 :=
  .step 978793 (.zero _ _) row158_281 (by decide +kernel)

private theorem row158_283 : Good 158 1 7 691983534803 4622901304870 :=
  .step 979821 (.zero _ _) row158_282 (by decide +kernel)

private theorem row158_284 : Good 158 1 8 656738270065 5017198657633 :=
  .step 980704 (.zero _ _) row158_283 (by decide +kernel)

private theorem row158_285 : Good 158 1 9 623313212592 5360141763471 :=
  .step 981478 (.zero _ _) row158_284 (by decide +kernel)

private theorem row158_286 : Good 158 1 10 591610464612 5655918916965 :=
  .step 982167 (.zero _ _) row158_285 (by decide +kernel)

private theorem row158_287 : Good 158 1 11 561538247092 5908423444182 :=
  .step 982789 (.zero _ _) row158_286 (by decide +kernel)

private theorem row158_288 : Good 158 1 12 533010228308 6121272842457 :=
  .step 983355 (.zero _ _) row158_287 (by decide +kernel)

private theorem row158_289 : Good 158 1 13 505945087048 6297827514586 :=
  .step 983874 (.zero _ _) row158_288 (by decide +kernel)

private theorem row158_290 : Good 158 1 14 480266148659 6441208312035 :=
  .step 984354 (.zero _ _) row158_289 (by decide +kernel)

private theorem row158_291 : Good 158 1 15 455901008603 6554312032102 :=
  .step 984800 (.zero _ _) row158_290 (by decide +kernel)

private theorem row158_292 : Good 158 1 16 432781268003 6639826711050 :=
  .step 985217 (.zero _ _) row158_291 (by decide +kernel)

private theorem row158_293 : Good 158 1 17 410842245511 6700245145213 :=
  .step 985608 (.zero _ _) row158_292 (by decide +kernel)

private theorem row158_294 : Good 158 1 18 390022759385 6737878125050 :=
  .step 985976 (.zero _ _) row158_293 (by decide +kernel)

private theorem row158_295 : Good 158 1 19 370264942679 6754867138158 :=
  .step 986325 (.zero _ _) row158_294 (by decide +kernel)

private theorem row158_296 : Good 158 1 20 351513975470 6753194454681 :=
  .step 986655 (.zero _ _) row158_295 (by decide +kernel)

private theorem row158_297 : Good 158 1 21 333717971960 6734694949178 :=
  .step 986969 (.zero _ _) row158_296 (by decide +kernel)

private theorem row158_298 : Good 158 1 22 316827779730 6701065430553 :=
  .step 987268 (.zero _ _) row158_297 (by decide +kernel)

private theorem row158_299 : Good 158 1 1 948260034099 901012414143 :=
  .step 964601 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_300 : Good 158 1 2 899499463317 1710922799049 :=
  .step 970909 (.zero _ _) row158_299 (by decide +kernel)

private theorem row158_301 : Good 158 1 3 853384037217 2436770120576 :=
  .step 973968 (.zero _ _) row158_300 (by decide +kernel)

private theorem row158_302 : Good 158 1 4 809719703355 3085059924077 :=
  .step 976010 (.zero _ _) row158_301 (by decide +kernel)

private theorem row158_303 : Good 158 1 5 768351316006 3661827455136 :=
  .step 977547 (.zero _ _) row158_302 (by decide +kernel)

private theorem row158_304 : Good 158 1 6 729143318945 4172679051763 :=
  .step 978779 (.zero _ _) row158_303 (by decide +kernel)

private theorem row158_305 : Good 158 1 7 691973175754 4622826515023 :=
  .step 979809 (.zero _ _) row158_304 (by decide +kernel)

private theorem row158_306 : Good 158 1 8 656728097560 5017115454456 :=
  .step 980694 (.zero _ _) row158_305 (by decide +kernel)

private theorem row158_307 : Good 158 1 9 623303266922 5360050864046 :=
  .step 981469 (.zero _ _) row158_306 (by decide +kernel)

private theorem row158_308 : Good 158 1 10 591600779705 5655821091185 :=
  .step 982159 (.zero _ _) row158_307 (by decide +kernel)

private theorem row158_309 : Good 158 1 11 561528822134 5908319176233 :=
  .step 982781 (.zero _ _) row158_308 (by decide +kernel)

private theorem row158_310 : Good 158 1 12 533001089412 6121162938839 :=
  .step 983348 (.zero _ _) row158_309 (by decide +kernel)

private theorem row158_311 : Good 158 1 13 505936255536 6297712796130 :=
  .step 983868 (.zero _ _) row158_310 (by decide +kernel)

private theorem row158_312 : Good 158 1 14 480257616808 6441089256878 :=
  .step 984348 (.zero _ _) row158_311 (by decide +kernel)

private theorem row158_313 : Good 158 1 15 455892792166 6554189447067 :=
  .step 984795 (.zero _ _) row158_312 (by decide +kernel)

private theorem row158_314 : Good 158 1 16 432773356858 6639701038464 :=
  .step 985212 (.zero _ _) row158_313 (by decide +kernel)

private theorem row158_315 : Good 158 1 17 410834629753 6700116802629 :=
  .step 985603 (.zero _ _) row158_314 (by decide +kernel)

private theorem row158_316 : Good 158 1 18 390015449376 6737747863139 :=
  .step 985972 (.zero _ _) row158_315 (by decide +kernel)

private theorem row158_317 : Good 158 1 19 370257907898 6754734970305 :=
  .step 986320 (.zero _ _) row158_316 (by decide +kernel)

private theorem row158_318 : Good 158 1 20 351507224777 6753061084308 :=
  .step 986651 (.zero _ _) row158_317 (by decide +kernel)

private theorem row158_319 : Good 158 1 21 333711494561 6734560698822 :=
  .step 986965 (.zero _ _) row158_318 (by decide +kernel)

private theorem row158_320 : Good 158 1 1 948252759602 901001697057 :=
  .step 964458 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_321 : Good 158 1 2 899490133185 1710900164507 :=
  .step 970858 (.zero _ _) row158_320 (by decide +kernel)

private theorem row158_322 : Good 158 1 3 853373792856 2436735494766 :=
  .step 973937 (.zero _ _) row158_321 (by decide +kernel)

private theorem row158_323 : Good 158 1 4 809709049281 3085013736150 :=
  .step 975988 (.zero _ _) row158_322 (by decide +kernel)

private theorem row158_324 : Good 158 1 5 768340483425 3661770133109 :=
  .step 977529 (.zero _ _) row158_323 (by decide +kernel)

private theorem row158_325 : Good 158 1 6 729132506942 4172611486610 :=
  .step 978765 (.zero _ _) row158_324 (by decide +kernel)

private theorem row158_326 : Good 158 1 7 691962482898 4622749445580 :=
  .step 979797 (.zero _ _) row158_325 (by decide +kernel)

private theorem row158_327 : Good 158 1 8 656717574145 5017029509577 :=
  .step 980683 (.zero _ _) row158_326 (by decide +kernel)

private theorem row158_328 : Good 158 1 9 623292955882 5359956751385 :=
  .step 981459 (.zero _ _) row158_327 (by decide +kernel)

private theorem row158_329 : Good 158 1 10 591590748015 5655719885281 :=
  .step 982151 (.zero _ _) row158_328 (by decide +kernel)

private theorem row158_330 : Good 158 1 11 561519097067 5908211707211 :=
  .step 982774 (.zero _ _) row158_329 (by decide +kernel)

private theorem row158_331 : Good 158 1 12 532991665657 6121049725008 :=
  .step 983341 (.zero _ _) row158_330 (by decide +kernel)

private theorem row158_332 : Good 158 1 13 505927127522 6297594338198 :=
  .step 983861 (.zero _ _) row158_331 (by decide +kernel)

private theorem row158_333 : Good 158 1 14 480248803508 6440966382565 :=
  .step 984342 (.zero _ _) row158_332 (by decide +kernel)

private theorem row158_334 : Good 158 1 15 455884285077 6554062630198 :=
  .step 984789 (.zero _ _) row158_333 (by decide +kernel)

private theorem row158_335 : Good 158 1 16 432765169804 6639571083569 :=
  .step 985207 (.zero _ _) row158_334 (by decide +kernel)

private theorem row158_336 : Good 158 1 17 410826752076 6699984143077 :=
  .step 985598 (.zero _ _) row158_335 (by decide +kernel)

private theorem row158_337 : Good 158 1 18 390007870677 6737612906615 :=
  .step 985967 (.zero _ _) row158_336 (by decide +kernel)

private theorem row158_338 : Good 158 1 19 370250637057 6754598457080 :=
  .step 986316 (.zero _ _) row158_337 (by decide +kernel)

private theorem row158_339 : Good 158 1 20 351500249981 6752923372486 :=
  .step 986647 (.zero _ _) row158_338 (by decide +kernel)

private theorem row158_340 : Good 158 1 1 948245075920 900990472765 :=
  .step 964307 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_341 : Good 158 1 2 899480319411 1710876478910 :=
  .step 970805 (.zero _ _) row158_340 (by decide +kernel)

private theorem row158_342 : Good 158 1 3 853363044670 2436699299959 :=
  .step 973905 (.zero _ _) row158_341 (by decide +kernel)

private theorem row158_343 : Good 158 1 4 809697874694 3084965430915 :=
  .step 975965 (.zero _ _) row158_342 (by decide +kernel)

private theorem row158_344 : Good 158 1 5 768329156919 3661710338804 :=
  .step 977511 (.zero _ _) row158_343 (by decide +kernel)

private theorem row158_345 : Good 158 1 6 729121188204 4172540896214 :=
  .step 978750 (.zero _ _) row158_344 (by decide +kernel)

private theorem row158_346 : Good 158 1 7 691951273141 4622668790745 :=
  .step 979784 (.zero _ _) row158_345 (by decide +kernel)

private theorem row158_347 : Good 158 1 8 656706560162 5016939696209 :=
  .step 980672 (.zero _ _) row158_346 (by decide +kernel)

private theorem row158_348 : Good 158 1 9 623282211570 5359858818796 :=
  .step 981450 (.zero _ _) row158_347 (by decide +kernel)

private theorem row158_349 : Good 158 1 10 591580274458 5655614352963 :=
  .step 982142 (.zero _ _) row158_348 (by decide +kernel)

private theorem row158_350 : Good 158 1 11 561508923556 5908099410223 :=
  .step 982766 (.zero _ _) row158_349 (by decide +kernel)

private theorem row158_351 : Good 158 1 12 532981816246 6120931521156 :=
  .step 983334 (.zero _ _) row158_350 (by decide +kernel)

private theorem row158_352 : Good 158 1 13 505917621581 6297471095214 :=
  .step 983855 (.zero _ _) row158_351 (by decide +kernel)

private theorem row158_353 : Good 158 1 14 480239631466 6440838622048 :=
  .step 984336 (.zero _ _) row158_352 (by decide +kernel)

private theorem row158_354 : Good 158 1 15 455875437449 6553930848331 :=
  .step 984783 (.zero _ _) row158_353 (by decide +kernel)

private theorem row158_355 : Good 158 1 16 432756637208 6639435751464 :=
  .step 985201 (.zero _ _) row158_354 (by decide +kernel)

private theorem row158_356 : Good 158 1 17 410818546376 6699846063264 :=
  .step 985593 (.zero _ _) row158_355 (by decide +kernel)

private theorem row158_357 : Good 158 1 18 390000000626 6737472861285 :=
  .step 985963 (.zero _ _) row158_356 (by decide +kernel)

private theorem row158_358 : Good 158 1 19 370243089626 6754456846050 :=
  .step 986312 (.zero _ _) row158_357 (by decide +kernel)

private theorem row158_359 : Good 158 1 1 948237033596 900978827215 :=
  .step 964149 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_360 : Good 158 1 2 899470069912 1710851872756 :=
  .step 970750 (.zero _ _) row158_359 (by decide +kernel)

private theorem row158_361 : Good 158 1 3 853351838114 2436661704935 :=
  .step 973872 (.zero _ _) row158_360 (by decide +kernel)

private theorem row158_362 : Good 158 1 4 809686222719 3084915211274 :=
  .step 975941 (.zero _ _) row158_361 (by decide +kernel)

private theorem row158_363 : Good 158 1 5 768317337252 3661648092660 :=
  .step 977492 (.zero _ _) row158_362 (by decide +kernel)

private theorem row158_364 : Good 158 1 6 729109401472 4172467538466 :=
  .step 978735 (.zero _ _) row158_363 (by decide +kernel)

private theorem row158_365 : Good 158 1 7 691939619250 4622585090237 :=
  .step 979771 (.zero _ _) row158_364 (by decide +kernel)

private theorem row158_366 : Good 158 1 8 656695124670 5016846592851 :=
  .step 980661 (.zero _ _) row158_365 (by decide +kernel)

private theorem row158_367 : Good 158 1 9 623271034885 5359757089071 :=
  .step 981440 (.zero _ _) row158_366 (by decide +kernel)

private theorem row158_368 : Good 158 1 10 591569390524 5655504825980 :=
  .step 982133 (.zero _ _) row158_367 (by decide +kernel)

private theorem row158_369 : Good 158 1 11 561498360533 5907982950056 :=
  .step 982758 (.zero _ _) row158_368 (by decide +kernel)

private theorem row158_370 : Good 158 1 12 532971569579 6120808682233 :=
  .step 983326 (.zero _ _) row158_369 (by decide +kernel)

private theorem row158_371 : Good 158 1 13 505907712450 6297342753034 :=
  .step 983848 (.zero _ _) row158_370 (by decide +kernel)

private theorem row158_372 : Good 158 1 14 480230076702 6440705654012 :=
  .step 984330 (.zero _ _) row158_371 (by decide +kernel)

private theorem row158_373 : Good 158 1 15 455866250005 6553794123838 :=
  .step 984778 (.zero _ _) row158_372 (by decide +kernel)

private theorem row158_374 : Good 158 1 16 432747804308 6639295770693 :=
  .step 985196 (.zero _ _) row158_373 (by decide +kernel)

private theorem row158_375 : Good 158 1 17 410810055599 6699703296331 :=
  .step 985588 (.zero _ _) row158_374 (by decide +kernel)

private theorem row158_376 : Good 158 1 18 389991839903 6737327749196 :=
  .step 985958 (.zero _ _) row158_375 (by decide +kernel)

private theorem row158_377 : Good 158 1 1 948228530449 900966625613 :=
  .step 963982 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_378 : Good 158 1 2 899459287740 1710826129225 :=
  .step 970693 (.zero _ _) row158_377 (by decide +kernel)

private theorem row158_379 : Good 158 1 3 853340036275 2436622268040 :=
  .step 973837 (.zero _ _) row158_378 (by decide +kernel)

private theorem row158_380 : Good 158 1 4 809673963448 3084862535704 :=
  .step 975916 (.zero _ _) row158_379 (by decide +kernel)

private theorem row158_381 : Good 158 1 5 768304941312 3661582975188 :=
  .step 977473 (.zero _ _) row158_380 (by decide +kernel)

private theorem row158_382 : Good 158 1 6 729097029860 4172390703914 :=
  .step 978719 (.zero _ _) row158_381 (by decide +kernel)

private theorem row158_383 : Good 158 1 7 691927410299 4622497564467 :=
  .step 979758 (.zero _ _) row158_382 (by decide +kernel)

private theorem row158_384 : Good 158 1 8 656683128287 5016749081596 :=
  .step 980649 (.zero _ _) row158_383 (by decide +kernel)

private theorem row158_385 : Good 158 1 9 623259325862 5359650668998 :=
  .step 981430 (.zero _ _) row158_384 (by decide +kernel)

private theorem row158_386 : Good 158 1 10 591558001335 5655390365367 :=
  .step 982124 (.zero _ _) row158_385 (by decide +kernel)

private theorem row158_387 : Good 158 1 11 561487317944 5907861348849 :=
  .step 982750 (.zero _ _) row158_386 (by decide +kernel)

private theorem row158_388 : Good 158 1 12 532960895252 6120680857989 :=
  .step 983319 (.zero _ _) row158_387 (by decide +kernel)

private theorem row158_389 : Good 158 1 13 505897397380 6297209290103 :=
  .step 983841 (.zero _ _) row158_388 (by decide +kernel)

private theorem row158_390 : Good 158 1 14 480220111845 6440567111374 :=
  .step 984323 (.zero _ _) row158_389 (by decide +kernel)

private theorem row158_391 : Good 158 1 15 455856626307 6553651035158 :=
  .step 984771 (.zero _ _) row158_390 (by decide +kernel)

private theorem row158_392 : Good 158 1 16 432738535006 6639148997324 :=
  .step 985190 (.zero _ _) row158_391 (by decide +kernel)

private theorem row158_393 : Good 158 1 17 410801150547 6699553682143 :=
  .step 985583 (.zero _ _) row158_392 (by decide +kernel)

private theorem row158_394 : Good 158 1 1 948219566024 900953882545 :=
  .step 963806 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_395 : Good 158 1 2 899447972436 1710799265185 :=
  .step 970634 (.zero _ _) row158_394 (by decide +kernel)

private theorem row158_396 : Good 158 1 3 853327728572 2436581306823 :=
  .step 973802 (.zero _ _) row158_395 (by decide +kernel)

private theorem row158_397 : Good 158 1 4 809661224176 3084807969777 :=
  .step 975891 (.zero _ _) row158_396 (by decide +kernel)

private theorem row158_398 : Good 158 1 5 768292089890 3661515638577 :=
  .step 977454 (.zero _ _) row158_397 (by decide +kernel)

private theorem row158_399 : Good 158 1 6 729084226012 4172311358076 :=
  .step 978703 (.zero _ _) row158_398 (by decide +kernel)

private theorem row158_400 : Good 158 1 7 691914755149 4622407011194 :=
  .step 979744 (.zero _ _) row158_399 (by decide +kernel)

private theorem row158_401 : Good 158 1 8 656670708438 5016648296646 :=
  .step 980637 (.zero _ _) row158_400 (by decide +kernel)

private theorem row158_402 : Good 158 1 9 623247182609 5359540467192 :=
  .step 981419 (.zero _ _) row158_401 (by decide +kernel)

private theorem row158_403 : Good 158 1 10 591546200008 5655271923044 :=
  .step 982115 (.zero _ _) row158_402 (by decide +kernel)

private theorem row158_404 : Good 158 1 11 561475855129 5907735275933 :=
  .step 982741 (.zero _ _) row158_403 (by decide +kernel)

private theorem row158_405 : Good 158 1 12 532949794518 6120548078510 :=
  .step 983311 (.zero _ _) row158_404 (by decide +kernel)

private theorem row158_406 : Good 158 1 13 505886677560 6297070736139 :=
  .step 983834 (.zero _ _) row158_405 (by decide +kernel)

private theorem row158_407 : Good 158 1 14 480209787549 6440423711996 :=
  .step 984317 (.zero _ _) row158_406 (by decide +kernel)

private theorem row158_408 : Good 158 1 15 455846684896 6553503358194 :=
  .step 984765 (.zero _ _) row158_407 (by decide +kernel)

private theorem row158_409 : Good 158 1 16 432728964107 6638997579095 :=
  .step 985184 (.zero _ _) row158_408 (by decide +kernel)

private theorem row158_410 : Good 158 1 1 948210037920 900940469842 :=
  .step 963619 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_411 : Good 158 1 2 899436026841 1710771070043 :=
  .step 970573 (.zero _ _) row158_410 (by decide +kernel)

private theorem row158_412 : Good 158 1 3 853314732961 2436538236225 :=
  .step 973765 (.zero _ _) row158_411 (by decide +kernel)

private theorem row158_413 : Good 158 1 4 809647789721 3084750612375 :=
  .step 975865 (.zero _ _) row158_412 (by decide +kernel)

private theorem row158_414 : Good 158 1 5 768278498479 3661444613249 :=
  .step 977433 (.zero _ _) row158_413 (by decide +kernel)

private theorem row158_415 : Good 158 1 6 729070681923 4172227613080 :=
  .step 978686 (.zero _ _) row158_414 (by decide +kernel)

private theorem row158_416 : Good 158 1 7 691901397501 4622311617014 :=
  .step 979730 (.zero _ _) row158_415 (by decide +kernel)

private theorem row158_417 : Good 158 1 8 656657621880 5016542283618 :=
  .step 980625 (.zero _ _) row158_416 (by decide +kernel)

private theorem row158_418 : Good 158 1 9 623234406588 5359424701078 :=
  .step 981408 (.zero _ _) row158_417 (by decide +kernel)

private theorem row158_419 : Good 158 1 10 591533767468 5655147319136 :=
  .step 982105 (.zero _ _) row158_418 (by decide +kernel)

private theorem row158_420 : Good 158 1 11 561463793194 5907602782259 :=
  .step 982732 (.zero _ _) row158_419 (by decide +kernel)

private theorem row158_421 : Good 158 1 12 532938125108 6120408660223 :=
  .step 983303 (.zero _ _) row158_420 (by decide +kernel)

private theorem row158_422 : Good 158 1 13 505875391837 6296925025998 :=
  .step 983826 (.zero _ _) row158_421 (by decide +kernel)

private theorem row158_423 : Good 158 1 14 480198901315 6440272660155 :=
  .step 984310 (.zero _ _) row158_422 (by decide +kernel)

private theorem row158_424 : Good 158 1 15 455836210060 6553347904191 :=
  .step 984759 (.zero _ _) row158_423 (by decide +kernel)

private theorem row158_425 : Good 158 1 1 948199945516 900926406231 :=
  .step 963421 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_426 : Good 158 1 2 899423402666 1710741453075 :=
  .step 970509 (.zero _ _) row158_425 (by decide +kernel)

private theorem row158_427 : Good 158 1 3 853301048553 2436493078103 :=
  .step 973727 (.zero _ _) row158_426 (by decide +kernel)

private theorem row158_428 : Good 158 1 4 809633659237 3084690485167 :=
  .step 975838 (.zero _ _) row158_427 (by decide +kernel)

private theorem row158_429 : Good 158 1 5 768264246597 3661370340433 :=
  .step 977412 (.zero _ _) row158_428 (by decide +kernel)

private theorem row158_430 : Good 158 1 6 729056511070 4172140195759 :=
  .step 978669 (.zero _ _) row158_429 (by decide +kernel)

private theorem row158_431 : Good 158 1 7 691887409043 4622211918584 :=
  .step 979715 (.zero _ _) row158_430 (by decide +kernel)

private theorem row158_432 : Good 158 1 8 656643902542 5016431341537 :=
  .step 980612 (.zero _ _) row158_431 (by decide +kernel)

private theorem row158_433 : Good 158 1 9 623221030001 5359303685406 :=
  .step 981397 (.zero _ _) row158_432 (by decide +kernel)

private theorem row158_434 : Good 158 1 10 591520764916 5655017189493 :=
  .step 982095 (.zero _ _) row158_433 (by decide +kernel)

private theorem row158_435 : Good 158 1 11 561451190230 5907464527261 :=
  .step 982723 (.zero _ _) row158_434 (by decide +kernel)

private theorem row158_436 : Good 158 1 12 532925942162 6120263282174 :=
  .step 983295 (.zero _ _) row158_435 (by decide +kernel)

private theorem row158_437 : Good 158 1 13 505863644771 6296773528935 :=
  .step 983819 (.zero _ _) row158_436 (by decide +kernel)

private theorem row158_438 : Good 158 1 14 480187577160 6440115695471 :=
  .step 984303 (.zero _ _) row158_437 (by decide +kernel)

private theorem row158_439 : Good 158 1 1 948189135147 900911500568 :=
  .step 963209 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_440 : Good 158 1 2 899410001787 1710710210642 :=
  .step 970443 (.zero _ _) row158_439 (by decide +kernel)

private theorem row158_441 : Good 158 1 3 853286582253 2436445552282 :=
  .step 973688 (.zero _ _) row158_440 (by decide +kernel)

private theorem row158_442 : Good 158 1 4 809618744392 3084627239740 :=
  .step 975810 (.zero _ _) row158_441 (by decide +kernel)

private theorem row158_443 : Good 158 1 5 768249210264 3661292200940 :=
  .step 977390 (.zero _ _) row158_442 (by decide +kernel)

private theorem row158_444 : Good 158 1 6 729041557786 4172048172204 :=
  .step 978651 (.zero _ _) row158_443 (by decide +kernel)

private theorem row158_445 : Good 158 1 7 691872678051 4622107145431 :=
  .step 979700 (.zero _ _) row158_444 (by decide +kernel)

private theorem row158_446 : Good 158 1 8 656629478499 5016314914042 :=
  .step 980599 (.zero _ _) row158_445 (by decide +kernel)

private theorem row158_447 : Good 158 1 9 623206984587 5359176826606 :=
  .step 981386 (.zero _ _) row158_446 (by decide +kernel)

private theorem row158_448 : Good 158 1 10 591507127566 5654880908487 :=
  .step 982085 (.zero _ _) row158_447 (by decide +kernel)

private theorem row158_449 : Good 158 1 11 561437984745 5907319857979 :=
  .step 982714 (.zero _ _) row158_448 (by decide +kernel)

private theorem row158_450 : Good 158 1 12 532913159779 6120110940413 :=
  .step 983286 (.zero _ _) row158_449 (by decide +kernel)

private theorem row158_451 : Good 158 1 13 505851302604 6296614539950 :=
  .step 983811 (.zero _ _) row158_450 (by decide +kernel)

private theorem row158_452 : Good 158 1 1 948177605916 900895778087 :=
  .step 962983 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_453 : Good 158 1 2 899395775641 1710677259508 :=
  .step 970374 (.zero _ _) row158_452 (by decide +kernel)

private theorem row158_454 : Good 158 1 3 853271243041 2436395391069 :=
  .step 973647 (.zero _ _) row158_453 (by decide +kernel)

private theorem row158_455 : Good 158 1 4 809602958822 3084560541462 :=
  .step 975781 (.zero _ _) row158_454 (by decide +kernel)

private theorem row158_456 : Good 158 1 5 768233347693 3661210008471 :=
  .step 977368 (.zero _ _) row158_455 (by decide +kernel)

private theorem row158_457 : Good 158 1 6 729025820435 4171951562484 :=
  .step 978633 (.zero _ _) row158_456 (by decide +kernel)

private theorem row158_458 : Good 158 1 7 691857202972 4621997315133 :=
  .step 979685 (.zero _ _) row158_457 (by decide +kernel)

private theorem row158_459 : Good 158 1 8 656614348281 5016193016427 :=
  .step 980586 (.zero _ _) row158_458 (by decide +kernel)

private theorem row158_460 : Good 158 1 9 623192236627 5359043846640 :=
  .step 981374 (.zero _ _) row158_459 (by decide +kernel)

private theorem row158_461 : Good 158 1 10 591492792776 5654737876010 :=
  .step 982074 (.zero _ _) row158_460 (by decide +kernel)

private theorem row158_462 : Good 158 1 11 561424088239 5907167830124 :=
  .step 982704 (.zero _ _) row158_461 (by decide +kernel)

private theorem row158_463 : Good 158 1 12 532899721491 6119950986582 :=
  .step 983277 (.zero _ _) row158_462 (by decide +kernel)

private theorem row158_464 : Good 158 1 1 948165254765 900879127107 :=
  .step 962741 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_465 : Good 158 1 2 899380626429 1710642406596 :=
  .step 970302 (.zero _ _) row158_464 (by decide +kernel)

private theorem row158_466 : Good 158 1 3 853254983068 2436342472684 :=
  .step 973605 (.zero _ _) row158_465 (by decide +kernel)

private theorem row158_467 : Good 158 1 4 809586257126 3084490233333 :=
  .step 975751 (.zero _ _) row158_466 (by decide +kernel)

private theorem row158_468 : Good 158 1 5 768216535476 3661123158484 :=
  .step 977344 (.zero _ _) row158_467 (by decide +kernel)

private theorem row158_469 : Good 158 1 6 729009143889 4171849448289 :=
  .step 978614 (.zero _ _) row158_468 (by decide +kernel)

private theorem row158_470 : Good 158 1 7 691840800586 4621881160424 :=
  .step 979669 (.zero _ _) row158_469 (by decide +kernel)

private theorem row158_471 : Good 158 1 8 656598303892 5016064005163 :=
  .step 980572 (.zero _ _) row158_470 (by decide +kernel)

private theorem row158_472 : Good 158 1 9 623176588715 5358902997616 :=
  .step 981361 (.zero _ _) row158_471 (by decide +kernel)

private theorem row158_473 : Good 158 1 10 591477603821 5654586559438 :=
  .step 982063 (.zero _ _) row158_472 (by decide +kernel)

private theorem row158_474 : Good 158 1 11 561409380999 5907007164310 :=
  .step 982694 (.zero _ _) row158_473 (by decide +kernel)

private theorem row158_475 : Good 158 1 1 948151876220 900861306732 :=
  .step 962479 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_476 : Good 158 1 2 899364311504 1710605135302 :=
  .step 970226 (.zero _ _) row158_475 (by decide +kernel)

private theorem row158_477 : Good 158 1 3 853237482231 2436285798992 :=
  .step 973560 (.zero _ _) row158_476 (by decide +kernel)

private theorem row158_478 : Good 158 1 4 809568293117 3084414902450 :=
  .step 975719 (.zero _ _) row158_477 (by decide +kernel)

private theorem row158_479 : Good 158 1 5 768198525446 3661030413035 :=
  .step 977320 (.zero _ _) row158_478 (by decide +kernel)

private theorem row158_480 : Good 158 1 6 728991292649 4171740431233 :=
  .step 978594 (.zero _ _) row158_479 (by decide +kernel)

private theorem row158_481 : Good 158 1 7 691823247401 4621757141770 :=
  .step 979652 (.zero _ _) row158_480 (by decide +kernel)

private theorem row158_482 : Good 158 1 8 656581133226 5015926217337 :=
  .step 980557 (.zero _ _) row158_481 (by decide +kernel)

private theorem row158_483 : Good 158 1 9 623159904189 5358753089887 :=
  .step 981349 (.zero _ _) row158_482 (by decide +kernel)

private theorem row158_484 : Good 158 1 10 591461400356 5654425400555 :=
  .step 982051 (.zero _ _) row158_483 (by decide +kernel)

private theorem row158_485 : Good 158 1 1 948137366482 900842222372 :=
  .step 962195 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_486 : Good 158 1 2 899346780049 1710565378540 :=
  .step 970147 (.zero _ _) row158_485 (by decide +kernel)

private theorem row158_487 : Good 158 1 3 853218782203 2436225555714 :=
  .step 973514 (.zero _ _) row158_486 (by decide +kernel)

private theorem row158_488 : Good 158 1 4 809549148799 3084334943987 :=
  .step 975686 (.zero _ _) row158_487 (by decide +kernel)

private theorem row158_489 : Good 158 1 5 768179355254 3660932015680 :=
  .step 977295 (.zero _ _) row158_488 (by decide +kernel)

private theorem row158_490 : Good 158 1 6 728972302446 4171624778567 :=
  .step 978573 (.zero _ _) row158_489 (by decide +kernel)

private theorem row158_491 : Good 158 1 7 691804577328 4621625547136 :=
  .step 979634 (.zero _ _) row158_490 (by decide +kernel)

private theorem row158_492 : Good 158 1 8 656562902579 5015780231738 :=
  .step 980542 (.zero _ _) row158_491 (by decide +kernel)

private theorem row158_493 : Good 158 1 9 623142149002 5358593862799 :=
  .step 981335 (.zero _ _) row158_492 (by decide +kernel)

private theorem row158_494 : Good 158 1 1 948121519116 900821654017 :=
  .step 961885 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_495 : Good 158 1 2 899327740785 1710522533657 :=
  .step 970063 (.zero _ _) row158_494 (by decide +kernel)

private theorem row158_496 : Good 158 1 3 853198516733 2436160622318 :=
  .step 973465 (.zero _ _) row158_495 (by decide +kernel)

private theorem row158_497 : Good 158 1 4 809528476667 3084248965018 :=
  .step 975652 (.zero _ _) row158_496 (by decide +kernel)

private theorem row158_498 : Good 158 1 5 768158654986 3660826126282 :=
  .step 977268 (.zero _ _) row158_497 (by decide +kernel)

private theorem row158_499 : Good 158 1 6 728951860270 4171500640597 :=
  .step 978552 (.zero _ _) row158_498 (by decide +kernel)

private theorem row158_500 : Good 158 1 7 691784529326 4621484591237 :=
  .step 979616 (.zero _ _) row158_499 (by decide +kernel)

private theorem row158_501 : Good 158 1 8 656543330101 5015623844175 :=
  .step 980526 (.zero _ _) row158_500 (by decide +kernel)

private theorem row158_502 : Good 158 1 1 948104075822 900799330022 :=
  .step 961544 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_503 : Good 158 1 2 899306948616 1710476121306 :=
  .step 969974 (.zero _ _) row158_502 (by decide +kernel)

private theorem row158_504 : Good 158 1 3 853176498239 2436090472052 :=
  .step 973414 (.zero _ _) row158_503 (by decide +kernel)

private theorem row158_505 : Good 158 1 4 809506056272 3084156122498 :=
  .step 975616 (.zero _ _) row158_504 (by decide +kernel)

private theorem row158_506 : Good 158 1 5 768136295798 3660712157968 :=
  .step 977241 (.zero _ _) row158_505 (by decide +kernel)

private theorem row158_507 : Good 158 1 6 728929767813 4171366883659 :=
  .step 978529 (.zero _ _) row158_506 (by decide +kernel)

private theorem row158_508 : Good 158 1 7 691762879195 4621332765747 :=
  .step 979597 (.zero _ _) row158_507 (by decide +kernel)

private theorem row158_509 : Good 158 1 1 948084674933 900774867919 :=
  .step 961165 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_510 : Good 158 1 2 899284060402 1710425464084 :=
  .step 969880 (.zero _ _) row158_509 (by decide +kernel)

private theorem row158_511 : Good 158 1 3 853152356212 2436014014543 :=
  .step 973360 (.zero _ _) row158_510 (by decide +kernel)

private theorem row158_512 : Good 158 1 4 809481536070 3084055050815 :=
  .step 975578 (.zero _ _) row158_511 (by decide +kernel)

private theorem row158_513 : Good 158 1 5 768111823608 3660587885113 :=
  .step 977211 (.zero _ _) row158_512 (by decide +kernel)

private theorem row158_514 : Good 158 1 6 728905632197 4171221216702 :=
  .step 978505 (.zero _ _) row158_513 (by decide +kernel)

private theorem row158_515 : Good 158 1 1 948062850806 900747784388 :=
  .step 960739 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_516 : Good 158 1 2 899258586645 1710369591189 :=
  .step 969780 (.zero _ _) row158_515 (by decide +kernel)

private theorem row158_517 : Good 158 1 3 853125626251 2435929893440 :=
  .step 973303 (.zero _ _) row158_516 (by decide +kernel)

private theorem row158_518 : Good 158 1 4 809454475431 3083944047168 :=
  .step 975538 (.zero _ _) row158_517 (by decide +kernel)

private theorem row158_519 : Good 158 1 5 768084940819 3660451907685 :=
  .step 977181 (.zero _ _) row158_518 (by decide +kernel)

private theorem row158_520 : Good 158 1 1 948037930440 900717381814 :=
  .step 960253 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_521 : Good 158 1 2 899229745653 1710306939159 :=
  .step 969671 (.zero _ _) row158_520 (by decide +kernel)

private theorem row158_522 : Good 158 1 3 853095521786 2435835786025 :=
  .step 973242 (.zero _ _) row158_521 (by decide +kernel)

private theorem row158_523 : Good 158 1 4 809424128056 3083820200223 :=
  .step 975496 (.zero _ _) row158_522 (by decide +kernel)

private theorem row158_524 : Good 158 1 1 948008826437 900682526450 :=
  .step 959686 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_525 : Good 158 1 2 899196505825 1710235476283 :=
  .step 969553 (.zero _ _) row158_524 (by decide +kernel)

private theorem row158_526 : Good 158 1 3 853061019154 2435728703665 :=
  .step 973176 (.zero _ _) row158_525 (by decide +kernel)

private theorem row158_527 : Good 158 1 1 947973724858 900641336692 :=
  .step 959003 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_528 : Good 158 1 2 899156907633 1710151301969 :=
  .step 969421 (.zero _ _) row158_527 (by decide +kernel)

private theorem row158_529 : Good 158 1 1 947928995561 900590045714 :=
  .step 958134 (.zero _ _) (.last _) (by decide +kernel)

private theorem row158_530 : Good 158 2 1 997317551040 992498883938 :=
  .step 969039 row158_529 (.last _) (by decide +kernel)

private theorem row158_531 : Good 158 2 2 992279793075 1971109583279 :=
  .step 972894 row158_528 row158_530 (by decide +kernel)

private theorem row158_532 : Good 158 2 3 985151285988 2930363521498 :=
  .step 975256 row158_526 row158_531 (by decide +kernel)

private theorem row158_533 : Good 158 2 4 976168343583 3865611042543 :=
  .step 976964 row158_523 row158_532 (by decide +kernel)

private theorem row158_534 : Good 158 2 5 965545228384 4772936488329 :=
  .step 978305 row158_519 row158_533 (by decide +kernel)

private theorem row158_535 : Good 158 2 6 953477180050 5649082285518 :=
  .step 979409 row158_514 row158_534 (by decide +kernel)

private theorem row158_536 : Good 158 2 7 940142501899 6491380636951 :=
  .step 980347 row158_508 row158_535 (by decide +kernel)

private theorem row158_537 : Good 158 2 8 925704181109 7297691620607 :=
  .step 981164 row158_501 row158_536 (by decide +kernel)

private theorem row158_538 : Good 158 2 9 910311192334 8066346498263 :=
  .step 981886 row158_493 row158_537 (by decide +kernel)

private theorem row158_539 : Good 158 2 10 894099726140 8796096958910 :=
  .step 982535 row158_484 row158_538 (by decide +kernel)

private theorem row158_540 : Good 158 2 11 877194159395 9486067845022 :=
  .step 983123 row158_474 row158_539 (by decide +kernel)

private theorem row158_541 : Good 158 2 12 859708016718 10135714884437 :=
  .step 983661 row158_463 row158_540 (by decide +kernel)

private theorem row158_542 : Good 158 2 13 841744802301 10744785822564 :=
  .step 984156 row158_451 row158_541 (by decide +kernel)

private theorem row158_543 : Good 158 2 14 823398818154 11313285834989 :=
  .step 984616 row158_438 row158_542 (by decide +kernel)

private theorem row158_544 : Good 158 2 15 804755822042 11841444911385 :=
  .step 985045 row158_424 row158_543 (by decide +kernel)

private theorem row158_545 : Good 158 2 16 785893685587 12329688811526 :=
  .step 985446 row158_409 row158_544 (by decide +kernel)

private theorem row158_546 : Good 158 2 17 766883038650 12778613388365 :=
  .step 985824 row158_393 row158_545 (by decide +kernel)

private theorem row158_547 : Good 158 2 18 747787795404 13188960292960 :=
  .step 986181 row158_376 row158_546 (by decide +kernel)

private theorem row158_548 : Good 158 2 19 728665645531 13561594900268 :=
  .step 986518 row158_358 row158_547 (by decide +kernel)

private theorem row158_549 : Good 158 2 20 709568606428 13897488189791 :=
  .step 986839 row158_339 row158_548 (by decide +kernel)

private theorem row158_550 : Good 158 2 21 690543392086 14197697810961 :=
  .step 987144 row158_319 row158_549 (by decide +kernel)

private theorem row158_551 : Good 158 2 22 671631869349 14463353132526 :=
  .step 987435 row158_298 row158_550 (by decide +kernel)

private theorem row158_552 : Good 158 2 23 652871442180 14695641180360 :=
  .step 987714 row158_276 row158_551 (by decide +kernel)

private theorem row158_553 : Good 158 2 24 634295362724 14895792957763 :=
  .step 987981 row158_253 row158_552 (by decide +kernel)

private theorem row158_554 : Good 158 2 25 615933096290 15065072862162 :=
  .step 988237 row158_229 row158_553 (by decide +kernel)

private theorem row158_555 : Good 158 2 26 597810614274 15204768280213 :=
  .step 988483 row158_204 row158_554 (by decide +kernel)

private theorem row158_556 : Good 158 2 27 579950693045 15316180995576 :=
  .step 988720 row158_178 row158_555 (by decide +kernel)

private theorem row158_557 : Good 158 2 28 562373160371 15400618816237 :=
  .step 988949 row158_151 row158_556 (by decide +kernel)

private theorem row158_558 : Good 158 2 29 545095140443 15459388554864 :=
  .step 989170 row158_123 row158_557 (by decide +kernel)

private theorem row158_559 : Good 158 2 30 528131268226 15493789479187 :=
  .step 989383 row158_94 row158_558 (by decide +kernel)

private theorem row158_560 : Good 158 2 31 511493938186 15505109046289 :=
  .step 989590 row158_64 row158_559 (by decide +kernel)

theorem certificate158 : Good 158 2 32 495193451617 15494616815857 :=
  .step 989790 row158_33 row158_560 (by decide +kernel)

end Prophet58.Polar.Grid
