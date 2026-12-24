import Prophet58.PolarGrid

/-! Explicit affine minorants for two cutoff problems. -/
namespace Prophet58.Polar.Grid

private theorem row32_2 : Good 32 1 1 943079124513 896600830887 :=
  .step 872013 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_3 : Good 32 1 2 891323932455 1700647739496 :=
  .step 906417 (.zero _ _) row32_2 (by decide +kernel)

private theorem row32_4 : Good 32 1 3 843193265254 2420054590002 :=
  .step 922044 (.zero _ _) row32_3 (by decide +kernel)

private theorem row32_5 : Good 32 1 4 798123554423 3061771434788 :=
  .step 932034 (.zero _ _) row32_4 (by decide +kernel)

private theorem row32_6 : Good 32 1 5 755791585558 3632177135109 :=
  .step 939680 (.zero _ _) row32_5 (by decide +kernel)

private theorem row32_7 : Good 32 1 6 715949875327 4137079457434 :=
  .step 945782 (.zero _ _) row32_6 (by decide +kernel)

private theorem row32_8 : Good 32 1 7 678399637861 4581819806095 :=
  .step 950866 (.zero _ _) row32_7 (by decide +kernel)

private theorem row32_9 : Good 32 1 8 642972763227 4971323508792 :=
  .step 955226 (.zero _ _) row32_8 (by decide +kernel)

private theorem row32_10 : Good 32 1 9 609522707148 5310140380709 :=
  .step 959046 (.zero _ _) row32_9 (by decide +kernel)

private theorem row32_11 : Good 32 1 10 577919102119 5602477523894 :=
  .step 962447 (.zero _ _) row32_10 (by decide +kernel)

private theorem row32_12 : Good 32 1 11 548046337482 5852249407805 :=
  .step 965580 (.zero _ _) row32_11 (by decide +kernel)

private theorem row32_13 : Good 32 1 12 519794947688 6063036138837 :=
  .step 968364 (.zero _ _) row32_12 (by decide +kernel)

private theorem row32_14 : Good 32 1 13 493066834850 6238173721418 :=
  .step 970921 (.zero _ _) row32_13 (by decide +kernel)

private theorem row32_15 : Good 32 1 14 467772848280 6380769529725 :=
  .step 973339 (.zero _ _) row32_14 (by decide +kernel)

private theorem row32_16 : Good 32 1 15 443828796038 6493681205360 :=
  .step 975583 (.zero _ _) row32_15 (by decide +kernel)

private theorem row32_17 : Good 32 1 16 421155559018 6579538525596 :=
  .step 977632 (.zero _ _) row32_16 (by decide +kernel)

private theorem row32_18 : Good 32 1 17 399681616052 6640807769124 :=
  .step 979600 (.zero _ _) row32_17 (by decide +kernel)

private theorem row32_19 : Good 32 1 18 379339107366 6679755323061 :=
  .step 981453 (.zero _ _) row32_18 (by decide +kernel)

private theorem row32_20 : Good 32 1 19 360063859833 6698463641175 :=
  .step 983164 (.zero _ _) row32_19 (by decide +kernel)

private theorem row32_21 : Good 32 1 20 341797332009 6698886161962 :=
  .step 984825 (.zero _ _) row32_20 (by decide +kernel)

private theorem row32_22 : Good 32 1 21 324483824231 6682814751037 :=
  .step 986403 (.zero _ _) row32_21 (by decide +kernel)

private theorem row32_23 : Good 32 1 22 308071077642 6651905305771 :=
  .step 987907 (.zero _ _) row32_22 (by decide +kernel)

private theorem row32_24 : Good 32 1 23 292509980882 6607686663807 :=
  .step 989343 (.zero _ _) row32_23 (by decide +kernel)

private theorem row32_25 : Good 32 1 24 277754368321 6551570159368 :=
  .step 990718 (.zero _ _) row32_24 (by decide +kernel)

private theorem row32_26 : Good 32 1 25 263760777193 6484857120845 :=
  .step 992036 (.zero _ _) row32_25 (by decide +kernel)

private theorem row32_27 : Good 32 1 26 250488284132 6408747129631 :=
  .step 993302 (.zero _ _) row32_26 (by decide +kernel)

private theorem row32_28 : Good 32 1 27 237898314583 6324344697760 :=
  .step 994519 (.zero _ _) row32_27 (by decide +kernel)

private theorem row32_29 : Good 32 1 28 225954529063 6232667068222 :=
  .step 995693 (.zero _ _) row32_28 (by decide +kernel)

private theorem row32_30 : Good 32 1 29 214622622747 6134648917931 :=
  .step 996825 (.zero _ _) row32_29 (by decide +kernel)

private theorem row32_31 : Good 32 1 30 203870224441 6031148925832 :=
  .step 997918 (.zero _ _) row32_30 (by decide +kernel)

private theorem row32_32 : Good 32 1 31 193666787315 5922955554007 :=
  .step 998976 (.zero _ _) row32_31 (by decide +kernel)

private theorem row32_33 : Good 32 1 1 942978419612 896466951020 :=
  .step 870380 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_34 : Good 32 1 2 891202678622 1700370350226 :=
  .step 905934 (.zero _ _) row32_33 (by decide +kernel)

private theorem row32_35 : Good 32 1 3 843064532571 2419635890730 :=
  .step 921760 (.zero _ _) row32_34 (by decide +kernel)

private theorem row32_36 : Good 32 1 4 797992410529 3061218049697 :=
  .step 931831 (.zero _ _) row32_35 (by decide +kernel)

private theorem row32_37 : Good 32 1 5 755660657214 3631497534979 :=
  .step 939522 (.zero _ _) row32_36 (by decide +kernel)

private theorem row32_38 : Good 32 1 6 715820701377 4136283147993 :=
  .step 945653 (.zero _ _) row32_37 (by decide +kernel)

private theorem row32_39 : Good 32 1 7 678273123006 4580916330528 :=
  .step 950756 (.zero _ _) row32_38 (by decide +kernel)

private theorem row32_40 : Good 32 1 8 642849551280 4970323001291 :=
  .step 955132 (.zero _ _) row32_39 (by decide +kernel)

private theorem row32_41 : Good 32 1 9 609403161181 5309052362551 :=
  .step 958963 (.zero _ _) row32_40 (by decide +kernel)

private theorem row32_42 : Good 32 1 10 577803419806 5601310962810 :=
  .step 962372 (.zero _ _) row32_41 (by decide +kernel)

private theorem row32_43 : Good 32 1 11 547934640063 5851013004185 :=
  .step 965512 (.zero _ _) row32_42 (by decide +kernel)

private theorem row32_44 : Good 32 1 12 519687292869 6061738276436 :=
  .step 968302 (.zero _ _) row32_43 (by decide +kernel)

private theorem row32_45 : Good 32 1 13 492963227474 6236822296158 :=
  .step 970864 (.zero _ _) row32_44 (by decide +kernel)

private theorem row32_46 : Good 32 1 14 467673249451 6379371836509 :=
  .step 973286 (.zero _ _) row32_45 (by decide +kernel)

private theorem row32_47 : Good 32 1 15 443733154534 6492244273395 :=
  .step 975534 (.zero _ _) row32_46 (by decide +kernel)

private theorem row32_48 : Good 32 1 16 421063791254 6578068765995 :=
  .step 977586 (.zero _ _) row32_47 (by decide +kernel)

private theorem row32_49 : Good 32 1 17 399593632967 6639311249921 :=
  .step 979557 (.zero _ _) row32_48 (by decide +kernel)

private theorem row32_50 : Good 32 1 18 379254795930 6678237438519 :=
  .step 981412 (.zero _ _) row32_49 (by decide +kernel)

private theorem row32_51 : Good 32 1 19 359983106868 6696929482598 :=
  .step 983125 (.zero _ _) row32_50 (by decide +kernel)

private theorem row32_52 : Good 32 1 20 341720024414 6697340482649 :=
  .step 984788 (.zero _ _) row32_51 (by decide +kernel)

private theorem row32_53 : Good 32 1 21 324409849504 6681261994870 :=
  .step 986368 (.zero _ _) row32_52 (by decide +kernel)

private theorem row32_54 : Good 32 1 22 308000324220 6650349614494 :=
  .step 987874 (.zero _ _) row32_53 (by decide +kernel)

private theorem row32_55 : Good 32 1 23 292442323512 6606131542983 :=
  .step 989311 (.zero _ _) row32_54 (by decide +kernel)

private theorem row32_56 : Good 32 1 24 277689685585 6550018841687 :=
  .step 990687 (.zero _ _) row32_55 (by decide +kernel)

private theorem row32_57 : Good 32 1 25 263698951473 6483312579542 :=
  .step 992006 (.zero _ _) row32_56 (by decide +kernel)

private theorem row32_58 : Good 32 1 1 942871033357 896326630011 :=
  .step 868645 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_59 : Good 32 1 2 891074657250 1700080396150 :=
  .step 905443 (.zero _ _) row32_58 (by decide +kernel)

private theorem row32_60 : Good 32 1 3 842929245366 2419198972636 :=
  .step 921473 (.zero _ _) row32_59 (by decide +kernel)

private theorem row32_61 : Good 32 1 4 797855015815 3060641443178 :=
  .step 931627 (.zero _ _) row32_60 (by decide +kernel)

private theorem row32_62 : Good 32 1 5 755523809764 3630790362323 :=
  .step 939364 (.zero _ _) row32_61 (by decide +kernel)

private theorem row32_63 : Good 32 1 6 715685880971 4135455143371 :=
  .step 945523 (.zero _ _) row32_62 (by decide +kernel)

private theorem row32_64 : Good 32 1 7 678141295911 4579977970579 :=
  .step 950647 (.zero _ _) row32_63 (by decide +kernel)

private theorem row32_65 : Good 32 1 8 642721270022 4969284305123 :=
  .step 955037 (.zero _ _) row32_64 (by decide +kernel)

private theorem row32_66 : Good 32 1 9 609278777211 5307923201944 :=
  .step 958879 (.zero _ _) row32_65 (by decide +kernel)

private theorem row32_67 : Good 32 1 10 577683150948 5600100947717 :=
  .step 962297 (.zero _ _) row32_66 (by decide +kernel)

private theorem row32_68 : Good 32 1 11 547818593743 5849731165497 :=
  .step 965444 (.zero _ _) row32_67 (by decide +kernel)

private theorem row32_69 : Good 32 1 12 519575513849 6060393301281 :=
  .step 968240 (.zero _ _) row32_68 (by decide +kernel)

private theorem row32_70 : Good 32 1 13 492855708441 6235422358779 :=
  .step 970807 (.zero _ _) row32_69 (by decide +kernel)

private theorem row32_71 : Good 32 1 14 467569940064 6377924486862 :=
  .step 973233 (.zero _ _) row32_70 (by decide +kernel)

private theorem row32_72 : Good 32 1 15 443632828676 6490739324405 :=
  .step 975435 (.zero _ _) row32_71 (by decide +kernel)

private theorem row32_73 : Good 32 1 16 420967578805 6576530085972 :=
  .step 977540 (.zero _ _) row32_72 (by decide +kernel)

private theorem row32_74 : Good 32 1 17 399501411360 6637744810561 :=
  .step 979513 (.zero _ _) row32_73 (by decide +kernel)

private theorem row32_75 : Good 32 1 18 379166462009 6676649219497 :=
  .step 981371 (.zero _ _) row32_74 (by decide +kernel)

private theorem row32_76 : Good 32 1 19 359898554698 6695325140877 :=
  .step 983087 (.zero _ _) row32_75 (by decide +kernel)

private theorem row32_77 : Good 32 1 20 341639110613 6695724611019 :=
  .step 984751 (.zero _ _) row32_76 (by decide +kernel)

private theorem row32_78 : Good 32 1 21 324332451477 6679639209871 :=
  .step 986333 (.zero _ _) row32_77 (by decide +kernel)

private theorem row32_79 : Good 32 1 22 307926305100 6648723866971 :=
  .step 987840 (.zero _ _) row32_78 (by decide +kernel)

private theorem row32_80 : Good 32 1 23 292371580529 6604507169965 :=
  .step 989280 (.zero _ _) row32_79 (by decide +kernel)

private theorem row32_81 : Good 32 1 1 942756145070 896179118739 :=
  .step 866796 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_82 : Good 32 1 2 890939038007 1699776325435 :=
  .step 904943 (.zero _ _) row32_81 (by decide +kernel)

private theorem row32_83 : Good 32 1 3 842786667753 2418741778317 :=
  .step 921184 (.zero _ _) row32_82 (by decide +kernel)

private theorem row32_84 : Good 32 1 4 797710628130 3060038807151 :=
  .step 931421 (.zero _ _) row32_83 (by decide +kernel)

private theorem row32_85 : Good 32 1 5 755380297919 3630052057632 :=
  .step 939205 (.zero _ _) row32_84 (by decide +kernel)

private theorem row32_86 : Good 32 1 6 715544748150 4134591632092 :=
  .step 945393 (.zero _ _) row32_85 (by decide +kernel)

private theorem row32_87 : Good 32 1 7 678003450811 4578999966428 :=
  .step 950537 (.zero _ _) row32_86 (by decide +kernel)

private theorem row32_88 : Good 32 1 8 642587250634 4968202257788 :=
  .step 954941 (.zero _ _) row32_87 (by decide +kernel)

private theorem row32_89 : Good 32 1 9 609148954353 5306747685342 :=
  .step 958795 (.zero _ _) row32_88 (by decide +kernel)

private theorem row32_90 : Good 32 1 10 577557694748 5598841664294 :=
  .step 962221 (.zero _ _) row32_89 (by decide +kernel)

private theorem row32_91 : Good 32 1 11 547695604798 5848375530401 :=
  .step 965307 (.zero _ _) row32_90 (by decide +kernel)

private theorem row32_92 : Good 32 1 12 519457150675 6058971888372 :=
  .step 968178 (.zero _ _) row32_91 (by decide +kernel)

private theorem row32_93 : Good 32 1 13 492741944345 6233943787664 :=
  .step 970750 (.zero _ _) row32_92 (by decide +kernel)

private theorem row32_94 : Good 32 1 14 467460706467 6376396714969 :=
  .step 973180 (.zero _ _) row32_93 (by decide +kernel)

private theorem row32_95 : Good 32 1 15 443528046577 6489170013396 :=
  .step 975386 (.zero _ _) row32_94 (by decide +kernel)

private theorem row32_96 : Good 32 1 16 420867138163 6574926169233 :=
  .step 977494 (.zero _ _) row32_95 (by decide +kernel)

private theorem row32_97 : Good 32 1 17 399405198310 6636112858289 :=
  .step 979470 (.zero _ _) row32_96 (by decide +kernel)

private theorem row32_98 : Good 32 1 18 379074340128 6674995082618 :=
  .step 981330 (.zero _ _) row32_97 (by decide +kernel)

private theorem row32_99 : Good 32 1 19 359810388742 6693654324516 :=
  .step 983048 (.zero _ _) row32_98 (by decide +kernel)

private theorem row32_100 : Good 32 1 20 341554766637 6694042243205 :=
  .step 984714 (.zero _ _) row32_99 (by decide +kernel)

private theorem row32_101 : Good 32 1 1 942632666118 896023384800 :=
  .step 864817 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_102 : Good 32 1 2 890794791392 1699456199789 :=
  .step 904434 (.zero _ _) row32_101 (by decide +kernel)

private theorem row32_103 : Good 32 1 3 842635776651 2418261384622 :=
  .step 920892 (.zero _ _) row32_102 (by decide +kernel)

private theorem row32_104 : Good 32 1 4 797558325116 3059406634477 :=
  .step 931214 (.zero _ _) row32_103 (by decide +kernel)

private theorem row32_105 : Good 32 1 5 755229248434 3629278456114 :=
  .step 939045 (.zero _ _) row32_104 (by decide +kernel)

private theorem row32_106 : Good 32 1 6 715396475863 4133687864887 :=
  .step 945263 (.zero _ _) row32_105 (by decide +kernel)

private theorem row32_107 : Good 32 1 7 677858841582 4577977321169 :=
  .step 950427 (.zero _ _) row32_106 (by decide +kernel)

private theorem row32_108 : Good 32 1 8 642446856361 4967072000462 :=
  .step 954846 (.zero _ _) row32_107 (by decide +kernel)

private theorem row32_109 : Good 32 1 9 609013056007 5305520317463 :=
  .step 958710 (.zero _ _) row32_108 (by decide +kernel)

private theorem row32_110 : Good 32 1 10 577426509947 5597527934703 :=
  .step 962146 (.zero _ _) row32_109 (by decide +kernel)

private theorem row32_111 : Good 32 1 11 547569208269 5846985306774 :=
  .step 965239 (.zero _ _) row32_110 (by decide +kernel)

private theorem row32_112 : Good 32 1 12 519335556180 6057514532404 :=
  .step 968116 (.zero _ _) row32_111 (by decide +kernel)

private theorem row32_113 : Good 32 1 13 492625089532 6232427799905 :=
  .step 970692 (.zero _ _) row32_112 (by decide +kernel)

private theorem row32_114 : Good 32 1 14 467348516564 6374830241012 :=
  .step 973126 (.zero _ _) row32_113 (by decide +kernel)

private theorem row32_115 : Good 32 1 15 443420436681 6487560890473 :=
  .step 975336 (.zero _ _) row32_114 (by decide +kernel)

private theorem row32_116 : Good 32 1 16 420763992602 6573281494469 :=
  .step 977447 (.zero _ _) row32_115 (by decide +kernel)

private theorem row32_117 : Good 32 1 17 399306397845 6634439353897 :=
  .step 979426 (.zero _ _) row32_116 (by decide +kernel)

private theorem row32_118 : Good 32 1 18 378978937125 6673284296378 :=
  .step 981247 (.zero _ _) row32_117 (by decide +kernel)

private theorem row32_119 : Good 32 1 1 942499168969 895858050602 :=
  .step 862687 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_120 : Good 32 1 2 890640621989 1699117566300 :=
  .step 903917 (.zero _ _) row32_119 (by decide +kernel)

private theorem row32_121 : Good 32 1 3 842475346920 2417754300311 :=
  .step 920597 (.zero _ _) row32_120 (by decide +kernel)

private theorem row32_122 : Good 32 1 4 797396901606 3058740314757 :=
  .step 931005 (.zero _ _) row32_121 (by decide +kernel)

private theorem row32_123 : Good 32 1 5 755069520301 3628464088737 :=
  .step 938884 (.zero _ _) row32_122 (by decide +kernel)

private theorem row32_124 : Good 32 1 6 715239943528 4132737368201 :=
  .step 945132 (.zero _ _) row32_123 (by decide +kernel)

private theorem row32_125 : Good 32 1 7 677706369147 4576902602155 :=
  .step 950316 (.zero _ _) row32_124 (by decide +kernel)

private theorem row32_126 : Good 32 1 8 642298975348 4965884904330 :=
  .step 954750 (.zero _ _) row32_125 (by decide +kernel)

private theorem row32_127 : Good 32 1 9 608870094385 5304232483308 :=
  .step 958626 (.zero _ _) row32_126 (by decide +kernel)

private theorem row32_128 : Good 32 1 10 577288597808 5596150048141 :=
  .step 962070 (.zero _ _) row32_127 (by decide +kernel)

private theorem row32_129 : Good 32 1 11 547436403589 5845527697989 :=
  .step 965170 (.zero _ _) row32_128 (by decide +kernel)

private theorem row32_130 : Good 32 1 12 519207856897 6055986990690 :=
  .step 968053 (.zero _ _) row32_129 (by decide +kernel)

private theorem row32_131 : Good 32 1 13 492502470566 6230839898658 :=
  .step 970635 (.zero _ _) row32_130 (by decide +kernel)

private theorem row32_132 : Good 32 1 14 467230883411 6373190517756 :=
  .step 973073 (.zero _ _) row32_131 (by decide +kernel)

private theorem row32_133 : Good 32 1 15 443307662687 6485877188828 :=
  .step 975286 (.zero _ _) row32_132 (by decide +kernel)

private theorem row32_134 : Good 32 1 16 420655969212 6571561574221 :=
  .step 977401 (.zero _ _) row32_133 (by decide +kernel)

private theorem row32_135 : Good 32 1 17 399202989472 6632690226103 :=
  .step 979383 (.zero _ _) row32_134 (by decide +kernel)

private theorem row32_136 : Good 32 1 1 942353875721 895681411018 :=
  .step 860380 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_137 : Good 32 1 2 890474740878 1698756989719 :=
  .step 903390 (.zero _ _) row32_136 (by decide +kernel)

private theorem row32_138 : Good 32 1 3 842303686704 2417215655899 :=
  .step 920299 (.zero _ _) row32_137 (by decide +kernel)

private theorem row32_139 : Good 32 1 4 797224802389 3058033885468 :=
  .step 930795 (.zero _ _) row32_138 (by decide +kernel)

private theorem row32_140 : Good 32 1 5 754899641097 3627601884938 :=
  .step 938722 (.zero _ _) row32_139 (by decide +kernel)

private theorem row32_141 : Good 32 1 6 715073756575 4131732091178 :=
  .step 945000 (.zero _ _) row32_140 (by decide +kernel)

private theorem row32_142 : Good 32 1 7 677544749693 4575767158220 :=
  .step 950205 (.zero _ _) row32_141 (by decide +kernel)

private theorem row32_143 : Good 32 1 8 642142426132 4964631864736 :=
  .step 954654 (.zero _ _) row32_142 (by decide +kernel)

private theorem row32_144 : Good 32 1 9 608718883504 5302873859312 :=
  .step 958541 (.zero _ _) row32_143 (by decide +kernel)

private theorem row32_145 : Good 32 1 10 577142865080 5594697424737 :=
  .step 961994 (.zero _ _) row32_144 (by decide +kernel)

private theorem row32_146 : Good 32 1 11 547296212777 5843992294996 :=
  .step 965102 (.zero _ _) row32_145 (by decide +kernel)

private theorem row32_147 : Good 32 1 12 519073153001 6054378809137 :=
  .step 967990 (.zero _ _) row32_146 (by decide +kernel)

private theorem row32_148 : Good 32 1 13 492373181759 6229168649733 :=
  .step 970577 (.zero _ _) row32_147 (by decide +kernel)

private theorem row32_149 : Good 32 1 14 467106923197 6371465504170 :=
  .step 973020 (.zero _ _) row32_148 (by decide +kernel)

private theorem row32_150 : Good 32 1 15 443188909349 6484107000530 :=
  .step 975237 (.zero _ _) row32_149 (by decide +kernel)

private theorem row32_151 : Good 32 1 16 420542250456 6569753642276 :=
  .step 977354 (.zero _ _) row32_150 (by decide +kernel)

private theorem row32_152 : Good 32 1 1 942194580441 895491371820 :=
  .step 857864 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_153 : Good 32 1 2 890295117448 1698370637280 :=
  .step 902854 (.zero _ _) row32_152 (by decide +kernel)

private theorem row32_154 : Good 32 1 3 842118875665 2416639986538 :=
  .step 919998 (.zero _ _) row32_153 (by decide +kernel)

private theorem row32_155 : Good 32 1 4 797040210277 3057280421670 :=
  .step 930584 (.zero _ _) row32_154 (by decide +kernel)

private theorem row32_156 : Good 32 1 5 754717933088 3626683838162 :=
  .step 938560 (.zero _ _) row32_155 (by decide +kernel)

private theorem row32_157 : Good 32 1 6 714896365924 4130663148027 :=
  .step 944868 (.zero _ _) row32_156 (by decide +kernel)

private theorem row32_158 : Good 32 1 7 677372478196 4574560877335 :=
  .step 950093 (.zero _ _) row32_157 (by decide +kernel)

private theorem row32_159 : Good 32 1 8 641975747327 4963301623802 :=
  .step 954557 (.zero _ _) row32_158 (by decide +kernel)

private theorem row32_160 : Good 32 1 9 608558071221 5301432714959 :=
  .step 958456 (.zero _ _) row32_159 (by decide +kernel)

private theorem row32_161 : Good 32 1 10 576988029860 5593157684169 :=
  .step 961918 (.zero _ _) row32_160 (by decide +kernel)

private theorem row32_162 : Good 32 1 11 547147361654 5842365520385 :=
  .step 965033 (.zero _ _) row32_161 (by decide +kernel)

private theorem row32_163 : Good 32 1 12 518930263745 6052676249180 :=
  .step 967928 (.zero _ _) row32_162 (by decide +kernel)

private theorem row32_164 : Good 32 1 13 492236129268 6227400254190 :=
  .step 970519 (.zero _ _) row32_163 (by decide +kernel)

private theorem row32_165 : Good 32 1 14 466975573636 6369640741902 :=
  .step 972966 (.zero _ _) row32_164 (by decide +kernel)

private theorem row32_166 : Good 32 1 15 443063122281 6482234916781 :=
  .step 975187 (.zero _ _) row32_165 (by decide +kernel)

private theorem row32_167 : Good 32 1 1 942018374029 895285166008 :=
  .step 855097 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_168 : Good 32 1 2 890098894058 1697953055490 :=
  .step 902307 (.zero _ _) row32_167 (by decide +kernel)

private theorem row32_169 : Good 32 1 3 841918211344 2416019541992 :=
  .step 919694 (.zero _ _) row32_168 (by decide +kernel)

private theorem row32_170 : Good 32 1 4 796840522071 3056469934948 :=
  .step 930371 (.zero _ _) row32_169 (by decide +kernel)

private theorem row32_171 : Good 32 1 5 754521846247 3625697672378 :=
  .step 938396 (.zero _ _) row32_170 (by decide +kernel)

private theorem row32_172 : Good 32 1 6 714705316440 4129516322529 :=
  .step 944735 (.zero _ _) row32_171 (by decide +kernel)

private theorem row32_173 : Good 32 1 7 677187266022 4573268285124 :=
  .step 949981 (.zero _ _) row32_172 (by decide +kernel)

private theorem row32_174 : Good 32 1 8 641796805215 4961877677725 :=
  .step 954460 (.zero _ _) row32_173 (by decide +kernel)

private theorem row32_175 : Good 32 1 9 608385601983 5299891128878 :=
  .step 958370 (.zero _ _) row32_174 (by decide +kernel)

private theorem row32_176 : Good 32 1 10 576822143352 5591511921456 :=
  .step 961842 (.zero _ _) row32_175 (by decide +kernel)

private theorem row32_177 : Good 32 1 11 546988031643 5840627950456 :=
  .step 964964 (.zero _ _) row32_176 (by decide +kernel)

private theorem row32_178 : Good 32 1 12 518777409123 6050858530089 :=
  .step 967865 (.zero _ _) row32_177 (by decide +kernel)

private theorem row32_179 : Good 32 1 13 492089624726 6225513333833 :=
  .step 970461 (.zero _ _) row32_178 (by decide +kernel)

private theorem row32_180 : Good 32 1 1 941597790994 894807632245 :=
  .step 848560 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_181 : Good 32 1 2 889640281091 1696993069717 :=
  .step 901182 (.zero _ _) row32_180 (by decide +kernel)

private theorem row32_182 : Good 32 1 3 841438269566 2414552763382 :=
  .step 918763 (.zero _ _) row32_181 (by decide +kernel)

private theorem row32_183 : Good 32 1 4 796366515341 3054563042347 :=
  .step 929940 (.zero _ _) row32_182 (by decide +kernel)

private theorem row32_184 : Good 32 1 5 754058925200 3623386168139 :=
  .step 938066 (.zero _ _) row32_183 (by decide +kernel)

private theorem row32_185 : Good 32 1 6 714250778861 4126804340672 :=
  .step 944333 (.zero _ _) row32_184 (by decide +kernel)

private theorem row32_186 : Good 32 1 7 676743944860 4570190581048 :=
  .step 949643 (.zero _ _) row32_185 (by decide +kernel)

private theorem row32_187 : Good 32 1 8 641366394942 4958468517731 :=
  .step 954168 (.zero _ _) row32_186 (by decide +kernel)

private theorem row32_188 : Good 32 1 9 607971950064 5296209043077 :=
  .step 958199 (.zero _ _) row32_187 (by decide +kernel)

private theorem row32_189 : Good 32 1 10 576425194184 5587588449857 :=
  .step 961689 (.zero _ _) row32_188 (by decide +kernel)

private theorem row32_190 : Good 32 1 11 546607540298 5836492577864 :=
  .step 964825 (.zero _ _) row32_189 (by decide +kernel)

private theorem row32_191 : Good 32 1 12 518413060268 6046539247206 :=
  .step 967739 (.zero _ _) row32_190 (by decide +kernel)

private theorem row32_192 : Good 32 1 1 941339832254 894523366183 :=
  .step 844597 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_193 : Good 32 1 2 889365005918 1696426101948 :=
  .step 900603 (.zero _ _) row32_192 (by decide +kernel)

private theorem row32_194 : Good 32 1 3 841162178938 2413718490421 :=
  .step 918446 (.zero _ _) row32_193 (by decide +kernel)

private theorem row32_195 : Good 32 1 4 796095214682 3053480989920 :=
  .step 929722 (.zero _ _) row32_194 (by decide +kernel)

private theorem row32_196 : Good 32 1 5 753794949822 3622077208329 :=
  .step 937900 (.zero _ _) row32_195 (by decide +kernel)

private theorem row32_197 : Good 32 1 6 713995349920 4125289266598 :=
  .step 944198 (.zero _ _) row32_196 (by decide +kernel)

private theorem row32_198 : Good 32 1 7 676497701420 4568489745706 :=
  .step 949530 (.zero _ _) row32_197 (by decide +kernel)

private theorem row32_199 : Good 32 1 8 641129581487 4956601185874 :=
  .step 954070 (.zero _ _) row32_198 (by decide +kernel)

private theorem row32_200 : Good 32 1 9 607744626587 5294193623585 :=
  .step 958113 (.zero _ _) row32_199 (by decide +kernel)

private theorem row32_201 : Good 32 1 10 576207272091 5585442251948 :=
  .step 961612 (.zero _ _) row32_200 (by decide +kernel)

private theorem row32_202 : Good 32 1 11 546398869513 5834232076379 :=
  .step 964756 (.zero _ _) row32_201 (by decide +kernel)

private theorem row32_203 : Good 32 1 1 941034961432 894194348470 :=
  .step 839958 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_204 : Good 32 1 2 889044734489 1695773773564 :=
  .step 900012 (.zero _ _) row32_203 (by decide +kernel)

private theorem row32_205 : Good 32 1 3 840843332463 2412762308078 :=
  .step 918125 (.zero _ _) row32_204 (by decide +kernel)

private theorem row32_206 : Good 32 1 4 795783405663 3052244526190 :=
  .step 929503 (.zero _ _) row32_205 (by decide +kernel)

private theorem row32_207 : Good 32 1 5 753492578597 3620584820653 :=
  .step 937733 (.zero _ _) row32_206 (by decide +kernel)

private theorem row32_208 : Good 32 1 6 713703515062 4123564981636 :=
  .step 944062 (.zero _ _) row32_207 (by decide +kernel)

private theorem row32_209 : Good 32 1 7 676216928908 4566556898842 :=
  .step 949416 (.zero _ _) row32_208 (by decide +kernel)

private theorem row32_210 : Good 32 1 8 640860046194 4954482068434 :=
  .step 953972 (.zero _ _) row32_209 (by decide +kernel)

private theorem row32_211 : Good 32 1 9 607486286926 5291909209176 :=
  .step 958027 (.zero _ _) row32_210 (by decide +kernel)

private theorem row32_212 : Good 32 1 10 575959944869 5583012205297 :=
  .step 961535 (.zero _ _) row32_211 (by decide +kernel)

private theorem row32_213 : Good 32 1 1 940185785343 893308172981 :=
  .step 827286 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_214 : Good 32 1 2 888175921942 1694035136240 :=
  .step 898793 (.zero _ _) row32_213 (by decide +kernel)

private theorem row32_215 : Good 32 1 3 839989309918 2410231599516 :=
  .step 917474 (.zero _ _) row32_214 (by decide +kernel)

private theorem row32_216 : Good 32 1 4 794954790255 3048988272116 :=
  .step 929059 (.zero _ _) row32_215 (by decide +kernel)

private theorem row32_217 : Good 32 1 5 752693618250 3616670087464 :=
  .step 937396 (.zero _ _) row32_216 (by decide +kernel)

private theorem row32_218 : Good 32 1 6 712935854882 4119056847166 :=
  .step 943789 (.zero _ _) row32_217 (by decide +kernel)

private theorem row32_219 : Good 32 1 7 675480992321 4561517111673 :=
  .step 949186 (.zero _ _) row32_218 (by decide +kernel)

private theorem row32_220 : Good 32 1 8 640155640476 4948969268814 :=
  .step 953774 (.zero _ _) row32_219 (by decide +kernel)

private theorem row32_221 : Good 32 1 9 606812856736 5285978546800 :=
  .step 957854 (.zero _ _) row32_220 (by decide +kernel)

private theorem row32_222 : Good 32 1 1 938435222834 891564189292 :=
  .step 802266 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_223 : Good 32 1 2 886452700645 1690668463755 :=
  .step 897521 (.zero _ _) row32_222 (by decide +kernel)

private theorem row32_224 : Good 32 1 3 838326489959 2405383116766 :=
  .step 916807 (.zero _ _) row32_223 (by decide +kernel)

private theorem row32_225 : Good 32 1 4 793350102489 3042759000523 :=
  .step 928382 (.zero _ _) row32_224 (by decide +kernel)

private theorem row32_226 : Good 32 1 5 751152415620 3609192741274 :=
  .step 936884 (.zero _ _) row32_225 (by decide +kernel)

private theorem row32_227 : Good 32 1 6 711465066514 4110490459075 :=
  .step 943513 (.zero _ _) row32_226 (by decide +kernel)

private theorem row32_228 : Good 32 1 7 674078852876 4551982785282 :=
  .step 948955 (.zero _ _) row32_227 (by decide +kernel)

private theorem row32_229 : Good 32 1 8 638819856260 4938579777528 :=
  .step 953575 (.zero _ _) row32_228 (by decide +kernel)

private theorem row32_230 : Good 32 2 1 943174075649 896729220224 :=
  .step 873558 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_231 : Good 32 2 2 891439350022 1700914407833 :=
  .step 906893 (.zero _ _) row32_230 (by decide +kernel)

private theorem row32_232 : Good 32 2 3 843316324299 2420457654983 :=
  .step 922325 (.zero _ _) row32_231 (by decide +kernel)

private theorem row32_233 : Good 32 2 4 798249281126 3062304848073 :=
  .step 932236 (.zero _ _) row32_232 (by decide +kernel)

private theorem row32_234 : Good 32 2 5 755917341404 3632832782559 :=
  .step 939837 (.zero _ _) row32_233 (by decide +kernel)

private theorem row32_235 : Good 32 2 6 716074109964 4137848185834 :=
  .step 945910 (.zero _ _) row32_234 (by decide +kernel)

private theorem row32_236 : Good 32 2 7 678521398180 4582692145304 :=
  .step 950974 (.zero _ _) row32_235 (by decide +kernel)

private theorem row32_237 : Good 32 2 8 676448329583 5243568598407 :=
  .step 955321 row32_229 row32_236 (by decide +kernel)

private theorem row32_238 : Good 32 2 9 672825910069 5885779029230 :=
  .step 959130 row32_221 row32_237 (by decide +kernel)

private theorem row32_239 : Good 32 2 10 667804170312 6506463249210 :=
  .step 962596 row32_212 row32_238 (by decide +kernel)

private theorem row32_240 : Good 32 2 11 661529116701 7103252085702 :=
  .step 965647 row32_202 row32_239 (by decide +kernel)

private theorem row32_241 : Good 32 2 12 654152036134 7674371227867 :=
  .step 968426 row32_191 row32_240 (by decide +kernel)

private theorem row32_242 : Good 32 2 13 645819634963 8218547353409 :=
  .step 971035 row32_179 row32_241 (by decide +kernel)

private theorem row32_243 : Good 32 2 14 636645523665 8734592172322 :=
  .step 973391 row32_165 row32_242 (by decide +kernel)

private theorem row32_244 : Good 32 2 15 626736553640 9221641867208 :=
  .step 975583 row32_166 row32_243 (by decide +kernel)

private theorem row32_245 : Good 32 2 16 616203475069 9679299746039 :=
  .step 977678 row32_151 row32_244 (by decide +kernel)

private theorem row32_246 : Good 32 2 17 605139021682 10107286526696 :=
  .step 979600 row32_135 row32_245 (by decide +kernel)

private theorem row32_247 : Good 32 2 18 593628200819 10505540157384 :=
  .step 981453 row32_118 row32_246 (by decide +kernel)

private theorem row32_248 : Good 32 2 19 581747731788 10874169770530 :=
  .step 983203 row32_99 row32_247 (by decide +kernel)

private theorem row32_249 : Good 32 2 20 569562851549 11213352988247 :=
  .step 984862 row32_100 row32_248 (by decide +kernel)

private theorem row32_250 : Good 32 2 21 557141293432 11523574653924 :=
  .step 986438 row32_78 row32_249 (by decide +kernel)

private theorem row32_251 : Good 32 2 22 544539882578 11805345898572 :=
  .step 987941 row32_54 row32_250 (by decide +kernel)

private theorem row32_252 : Good 32 2 23 531802512429 12059104579704 :=
  .step 989343 row32_80 row32_251 (by decide +kernel)

private theorem row32_253 : Good 32 2 24 518983837291 12285720776772 :=
  .step 990718 row32_56 row32_252 (by decide +kernel)

private theorem row32_254 : Good 32 2 25 506122285068 12485876618237 :=
  .step 992036 row32_57 row32_253 (by decide +kernel)

private theorem row32_255 : Good 32 2 26 493258732952 12660471616457 :=
  .step 993302 row32_27 row32_254 (by decide +kernel)

private theorem row32_256 : Good 32 2 27 480423881604 12810294602469 :=
  .step 994519 row32_28 row32_255 (by decide +kernel)

private theorem row32_257 : Good 32 2 28 467648140114 12936250157819 :=
  .step 995693 row32_29 row32_256 (by decide +kernel)

private theorem row32_258 : Good 32 2 29 454958589388 13039269438283 :=
  .step 996825 row32_30 row32_257 (by decide +kernel)

private theorem row32_259 : Good 32 2 30 442379290545 13120303060071 :=
  .step 997918 row32_31 row32_258 (by decide +kernel)

private theorem row32_260 : Good 32 2 31 429931556227 13180314605570 :=
  .step 998976 row32_32 row32_259 (by decide +kernel)

private theorem row32_261 : Good 32 1 26 250429201572 6407212091032 :=
  .step 993273 (.zero _ _) row32_57 (by decide +kernel)

private theorem row32_262 : Good 32 1 27 237841877059 6322821978403 :=
  .step 994492 (.zero _ _) row32_261 (by decide +kernel)

private theorem row32_263 : Good 32 1 28 225900617457 6231158608493 :=
  .step 995666 (.zero _ _) row32_262 (by decide +kernel)

private theorem row32_264 : Good 32 1 24 277622087212 6548399194448 :=
  .step 990657 (.zero _ _) row32_80 (by decide +kernel)

private theorem row32_265 : Good 32 1 25 263634370573 6481700734591 :=
  .step 991977 (.zero _ _) row32_264 (by decide +kernel)

private theorem row32_266 : Good 32 1 21 324251797283 6677950071939 :=
  .step 986298 (.zero _ _) row32_100 (by decide +kernel)

private theorem row32_267 : Good 32 1 22 307849210515 6647032404597 :=
  .step 987807 (.zero _ _) row32_266 (by decide +kernel)

private theorem row32_268 : Good 32 1 23 292297902710 6602817161681 :=
  .step 989248 (.zero _ _) row32_267 (by decide +kernel)

private theorem row32_269 : Good 32 1 19 359719108711 6691926663239 :=
  .step 983009 (.zero _ _) row32_118 (by decide +kernel)

private theorem row32_270 : Good 32 1 20 341467466862 6692302993147 :=
  .step 984677 (.zero _ _) row32_269 (by decide +kernel)

private theorem row32_271 : Good 32 1 21 324168337283 6676204157154 :=
  .step 986263 (.zero _ _) row32_270 (by decide +kernel)

private theorem row32_272 : Good 32 1 18 378879987015 6671512234955 :=
  .step 981206 (.zero _ _) row32_135 (by decide +kernel)

private theorem row32_273 : Good 32 1 19 359624462155 6690137515585 :=
  .step 982970 (.zero _ _) row32_272 (by decide +kernel)

private theorem row32_274 : Good 32 1 20 341376971666 6690502216693 :=
  .step 984640 (.zero _ _) row32_273 (by decide +kernel)

private theorem row32_275 : Good 32 1 17 399094155803 6630851886611 :=
  .step 979339 (.zero _ _) row32_151 (by decide +kernel)

private theorem row32_276 : Good 32 1 18 378775888170 6669650412539 :=
  .step 981165 (.zero _ _) row32_275 (by decide +kernel)

private theorem row32_277 : Good 32 1 16 420421879847 6567842785006 :=
  .step 977308 (.zero _ _) row32_166 (by decide +kernel)

private theorem row32_278 : Good 32 1 14 466835282335 6367695051303 :=
  .step 972913 (.zero _ _) row32_179 (by decide +kernel)

private theorem row32_279 : Good 32 1 15 442928851917 6480239731673 :=
  .step 975137 (.zero _ _) row32_278 (by decide +kernel)

private theorem row32_280 : Good 32 1 1 941821289196 895059010936 :=
  .step 852022 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_281 : Good 32 1 2 889882376469 1697497224894 :=
  .step 901750 (.zero _ _) row32_280 (by decide +kernel)

private theorem row32_282 : Good 32 1 3 841682778600 2415297189624 :=
  .step 919076 (.zero _ _) row32_281 (by decide +kernel)

private theorem row32_283 : Good 32 1 4 796607836100 3055531054103 :=
  .step 930156 (.zero _ _) row32_282 (by decide +kernel)

private theorem row32_284 : Good 32 1 5 754294515571 3624559798169 :=
  .step 938232 (.zero _ _) row32_283 (by decide +kernel)

private theorem row32_285 : Good 32 1 6 714484673439 4128197134686 :=
  .step 944602 (.zero _ _) row32_284 (by decide +kernel)

private theorem row32_286 : Good 32 1 7 676974015304 4571785130412 :=
  .step 949869 (.zero _ _) row32_285 (by decide +kernel)

private theorem row32_287 : Good 32 1 8 641591291229 4960247227699 :=
  .step 954363 (.zero _ _) row32_286 (by decide +kernel)

private theorem row32_288 : Good 32 1 9 608187978433 5298129468137 :=
  .step 958285 (.zero _ _) row32_287 (by decide +kernel)

private theorem row32_289 : Good 32 1 10 576632377530 5589633830669 :=
  .step 961765 (.zero _ _) row32_288 (by decide +kernel)

private theorem row32_290 : Good 32 1 11 546806058365 5838647838561 :=
  .step 964895 (.zero _ _) row32_289 (by decide +kernel)

private theorem row32_291 : Good 32 1 12 518603079921 6048789654323 :=
  .step 967802 (.zero _ _) row32_290 (by decide +kernel)

private theorem row32_292 : Good 32 1 13 491922751117 6223368105710 :=
  .step 970403 (.zero _ _) row32_291 (by decide +kernel)

private theorem row32_293 : Good 32 1 14 466675643398 6365484896588 :=
  .step 972859 (.zero _ _) row32_292 (by decide +kernel)

private theorem row32_294 : Good 32 1 12 518213385041 6044179265322 :=
  .step 967675 (.zero _ _) row32_202 (by decide +kernel)

private theorem row32_295 : Good 32 1 13 491550081384 6218591036559 :=
  .step 970287 (.zero _ _) row32_294 (by decide +kernel)

private theorem row32_296 : Good 32 1 11 546162286855 5831674714490 :=
  .step 964686 (.zero _ _) row32_212 (by decide +kernel)

private theorem row32_297 : Good 32 1 12 517987266583 6041512020395 :=
  .step 967612 (.zero _ _) row32_296 (by decide +kernel)

private theorem row32_298 : Good 32 1 1 940662820035 893801217579 :=
  .step 834360 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_299 : Good 32 1 2 888660236772 1694999420724 :=
  .step 899409 (.zero _ _) row32_298 (by decide +kernel)

private theorem row32_300 : Good 32 1 3 840463594961 2411632207462 :=
  .step 917801 (.zero _ _) row32_299 (by decide +kernel)

private theorem row32_301 : Good 32 1 4 795413880812 3050787676470 :=
  .step 929282 (.zero _ _) row32_300 (by decide +kernel)

private theorem row32_302 : Good 32 1 5 753135519773 3618830747904 :=
  .step 937565 (.zero _ _) row32_301 (by decide +kernel)

private theorem row32_303 : Good 32 1 6 713359883719 4121542593843 :=
  .step 943926 (.zero _ _) row32_302 (by decide +kernel)

private theorem row32_304 : Good 32 1 7 675887045898 4564293601548 :=
  .step 949301 (.zero _ _) row32_303 (by decide +kernel)

private theorem row32_305 : Good 32 1 8 640543935533 4952004089912 :=
  .step 953873 (.zero _ _) row32_304 (by decide +kernel)

private theorem row32_306 : Good 32 1 9 607183766481 5289241141917 :=
  .step 957940 (.zero _ _) row32_305 (by decide +kernel)

private theorem row32_307 : Good 32 1 10 575670700458 5580177042077 :=
  .step 961457 (.zero _ _) row32_306 (by decide +kernel)

private theorem row32_308 : Good 32 1 11 545885986528 5828694458489 :=
  .step 964617 (.zero _ _) row32_307 (by decide +kernel)

private theorem row32_309 : Good 32 1 10 575316649553 5576714902703 :=
  .step 961380 (.zero _ _) row32_221 (by decide +kernel)

private theorem row32_310 : Good 32 1 9 605538018062 5274813363236 :=
  .step 957592 (.zero _ _) row32_229 (by decide +kernel)

private theorem row32_311 : Good 32 2 1 942978419612 896466951020 :=
  .step 870380 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_312 : Good 32 2 2 891202678622 1700370350226 :=
  .step 905934 (.zero _ _) row32_311 (by decide +kernel)

private theorem row32_313 : Good 32 2 3 843064532571 2419635890730 :=
  .step 921760 (.zero _ _) row32_312 (by decide +kernel)

private theorem row32_314 : Good 32 2 4 797992410529 3061218049697 :=
  .step 931831 (.zero _ _) row32_313 (by decide +kernel)

private theorem row32_315 : Good 32 2 5 755660657214 3631497534979 :=
  .step 939522 (.zero _ _) row32_314 (by decide +kernel)

private theorem row32_316 : Good 32 2 6 715820701377 4136283147993 :=
  .step 945653 (.zero _ _) row32_315 (by decide +kernel)

private theorem row32_317 : Good 32 2 7 678273123006 4580916330528 :=
  .step 950756 (.zero _ _) row32_316 (by decide +kernel)

private theorem row32_318 : Good 32 2 8 642849551280 4970323001291 :=
  .step 955132 (.zero _ _) row32_317 (by decide +kernel)

private theorem row32_319 : Good 32 2 9 640908294429 5594892864123 :=
  .step 958963 row32_310 row32_318 (by decide +kernel)

private theorem row32_320 : Good 32 2 10 637507383497 6200565222938 :=
  .step 962447 row32_309 row32_319 (by decide +kernel)

private theorem row32_321 : Good 32 2 11 632771137168 6784567801377 :=
  .step 965512 row32_308 row32_320 (by decide +kernel)

private theorem row32_322 : Good 32 2 12 626853752853 7344931472436 :=
  .step 968302 row32_297 row32_321 (by decide +kernel)

private theorem row32_323 : Good 32 2 13 619895983798 7880081668842 :=
  .step 970864 row32_295 row32_322 (by decide +kernel)

private theorem row32_324 : Good 32 2 14 612035480568 8388925099761 :=
  .step 973286 row32_293 row32_323 (by decide +kernel)

private theorem row32_325 : Good 32 2 15 603378947944 8870423246188 :=
  .step 975534 row32_279 row32_324 (by decide +kernel)

private theorem row32_326 : Good 32 2 16 594032485960 9323930191513 :=
  .step 977632 row32_277 row32_325 (by decide +kernel)

private theorem row32_327 : Good 32 2 17 584092527000 9749040124137 :=
  .step 979557 row32_275 row32_326 (by decide +kernel)

private theorem row32_328 : Good 32 2 18 573641741764 10145469500086 :=
  .step 981371 row32_276 row32_327 (by decide +kernel)

private theorem row32_329 : Good 32 2 19 562766534619 10513324061065 :=
  .step 983125 row32_273 row32_328 (by decide +kernel)

private theorem row32_330 : Good 32 2 20 551534741333 10852674394061 :=
  .step 984788 row32_274 row32_329 (by decide +kernel)

private theorem row32_331 : Good 32 2 21 540017265207 11163919540737 :=
  .step 986368 row32_271 row32_330 (by decide +kernel)

private theorem row32_332 : Good 32 2 22 528273578727 11447485620442 :=
  .step 987874 row32_267 row32_331 (by decide +kernel)

private theorem row32_333 : Good 32 2 23 516353754474 11703816946540 :=
  .step 989311 row32_268 row32_332 (by decide +kernel)

private theorem row32_334 : Good 32 2 24 504310621296 11933621814912 :=
  .step 990687 row32_264 row32_333 (by decide +kernel)

private theorem row32_335 : Good 32 2 25 492184721035 12137511604069 :=
  .step 992006 row32_265 row32_334 (by decide +kernel)

private theorem row32_336 : Good 32 2 26 480019199471 12316327029573 :=
  .step 993273 row32_261 row32_335 (by decide +kernel)

private theorem row32_337 : Good 32 2 27 467846639211 12470796601148 :=
  .step 994492 row32_262 row32_336 (by decide +kernel)

private theorem row32_338 : Good 32 2 28 455699323982 12601771553141 :=
  .step 995666 row32_263 row32_337 (by decide +kernel)

private theorem row32_339 : Good 32 1 22 307769436527 6645284053845 :=
  .step 987773 (.zero _ _) row32_271 (by decide +kernel)

private theorem row32_340 : Good 32 1 21 324081844009 6674396830358 :=
  .step 986228 (.zero _ _) row32_274 (by decide +kernel)

private theorem row32_341 : Good 32 1 19 359524928868 6688258331598 :=
  .step 982931 (.zero _ _) row32_276 (by decide +kernel)

private theorem row32_342 : Good 32 1 20 341281837997 6688611376206 :=
  .step 984603 (.zero _ _) row32_341 (by decide +kernel)

private theorem row32_343 : Good 32 1 17 398979009964 6628909634051 :=
  .step 979295 (.zero _ _) row32_277 (by decide +kernel)

private theorem row32_344 : Good 32 1 18 378665798902 6667684040435 :=
  .step 981124 (.zero _ _) row32_343 (by decide +kernel)

private theorem row32_345 : Good 32 1 16 420293437977 6565806819073 :=
  .step 977261 (.zero _ _) row32_279 (by decide +kernel)

private theorem row32_346 : Good 32 1 17 398856204988 6626841080120 :=
  .step 979251 (.zero _ _) row32_345 (by decide +kernel)

private theorem row32_347 : Good 32 1 15 442776225336 6477975481983 :=
  .step 975087 (.zero _ _) row32_293 (by decide +kernel)

private theorem row32_348 : Good 32 1 16 420147578540 6563498300417 :=
  .step 977214 (.zero _ _) row32_347 (by decide +kernel)

private theorem row32_349 : Good 32 1 13 491740995168 6221036036308 :=
  .step 970345 (.zero _ _) row32_191 (by decide +kernel)

private theorem row32_350 : Good 32 1 14 466501886733 6363083570728 :=
  .step 972805 (.zero _ _) row32_349 (by decide +kernel)

private theorem row32_351 : Good 32 1 15 442610204741 6475516625388 :=
  .step 975037 (.zero _ _) row32_350 (by decide +kernel)

private theorem row32_352 : Good 32 1 14 466318138947 6360548588130 :=
  .step 972698 (.zero _ _) row32_295 (by decide +kernel)

private theorem row32_353 : Good 32 1 13 491334086006 6215829863963 :=
  .step 970229 (.zero _ _) row32_297 (by decide +kernel)

private theorem row32_354 : Good 32 1 12 517721713944 6038385837052 :=
  .step 967485 (.zero _ _) row32_308 (by decide +kernel)

private theorem row32_355 : Good 32 1 1 939522602308 892637936965 :=
  .step 817637 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_356 : Good 32 1 2 887515042416 1692734501607 :=
  .step 898164 (.zero _ _) row32_355 (by decide +kernel)

private theorem row32_357 : Good 32 1 3 839347801076 2408351917860 :=
  .step 917142 (.zero _ _) row32_356 (by decide +kernel)

private theorem row32_358 : Good 32 1 4 794337404385 3046582682573 :=
  .step 928835 (.zero _ _) row32_357 (by decide +kernel)

private theorem row32_359 : Good 32 1 5 752101801305 3613790146725 :=
  .step 937226 (.zero _ _) row32_358 (by decide +kernel)

private theorem row32_360 : Good 32 1 6 712369795377 4115751632929 :=
  .step 943651 (.zero _ _) row32_359 (by decide +kernel)

private theorem row32_361 : Good 32 1 7 674940374795 4557833082753 :=
  .step 949071 (.zero _ _) row32_360 (by decide +kernel)

private theorem row32_362 : Good 32 1 8 639639822891 4944949776534 :=
  .step 953675 (.zero _ _) row32_361 (by decide +kernel)

private theorem row32_363 : Good 32 1 9 606321037079 5281663892420 :=
  .step 957767 (.zero _ _) row32_362 (by decide +kernel)

private theorem row32_364 : Good 32 1 10 574847936480 5572142495030 :=
  .step 961302 (.zero _ _) row32_363 (by decide +kernel)

private theorem row32_365 : Good 32 1 11 545101668555 5820263360822 :=
  .step 964476 (.zero _ _) row32_364 (by decide +kernel)

private theorem row32_366 : Good 32 1 10 574103175437 5564895068289 :=
  .step 961225 (.zero _ _) row32_310 (by decide +kernel)

private theorem row32_367 : Good 32 2 1 942871033357 896326630011 :=
  .step 868645 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_368 : Good 32 2 2 891074657250 1700080396150 :=
  .step 905443 (.zero _ _) row32_367 (by decide +kernel)

private theorem row32_369 : Good 32 2 3 842929245366 2419198972636 :=
  .step 921473 (.zero _ _) row32_368 (by decide +kernel)

private theorem row32_370 : Good 32 2 4 797855015815 3060641443178 :=
  .step 931627 (.zero _ _) row32_369 (by decide +kernel)

private theorem row32_371 : Good 32 2 5 755523809764 3630790362323 :=
  .step 939364 (.zero _ _) row32_370 (by decide +kernel)

private theorem row32_372 : Good 32 2 6 715685880971 4135455143371 :=
  .step 945523 (.zero _ _) row32_371 (by decide +kernel)

private theorem row32_373 : Good 32 2 7 678141295911 4579977970579 :=
  .step 950647 (.zero _ _) row32_372 (by decide +kernel)

private theorem row32_374 : Good 32 2 8 642721270022 4969284305123 :=
  .step 955037 (.zero _ _) row32_373 (by decide +kernel)

private theorem row32_375 : Good 32 2 9 609278777211 5307923201944 :=
  .step 958879 (.zero _ _) row32_374 (by decide +kernel)

private theorem row32_376 : Good 32 2 10 607454661208 5898360327017 :=
  .step 962297 row32_366 row32_375 (by decide +kernel)

private theorem row32_377 : Good 32 2 11 604230975526 6469466568716 :=
  .step 965376 row32_365 row32_376 (by decide +kernel)

private theorem row32_378 : Good 32 2 12 599770944387 7019203334932 :=
  .step 968240 row32_354 row32_377 (by decide +kernel)

private theorem row32_379 : Good 32 2 13 594194446500 7545572144347 :=
  .step 970807 row32_353 row32_378 (by decide +kernel)

private theorem row32_380 : Good 32 2 14 587633463845 8047184161386 :=
  .step 973180 row32_352 row32_379 (by decide +kernel)

private theorem row32_381 : Good 32 2 15 580209038941 8522981613062 :=
  .step 975435 row32_351 row32_380 (by decide +kernel)

private theorem row32_382 : Good 32 2 16 572031481375 8972192721951 :=
  .step 977540 row32_348 row32_381 (by decide +kernel)

private theorem row32_383 : Good 32 2 17 563200482162 9394285261117 :=
  .step 979470 row32_346 row32_382 (by decide +kernel)

private theorem row32_384 : Good 32 2 18 553807143039 9788954303615 :=
  .step 981330 row32_344 row32_383 (by decide +kernel)

private theorem row32_385 : Good 32 2 19 543934403569 10156090990085 :=
  .step 983087 row32_341 row32_384 (by decide +kernel)

private theorem row32_386 : Good 32 2 20 533652830771 10495660699561 :=
  .step 984751 row32_342 row32_385 (by decide +kernel)

private theorem row32_387 : Good 32 2 21 523036441956 10807975261349 :=
  .step 986333 row32_340 row32_386 (by decide +kernel)

private theorem row32_388 : Good 32 2 22 512147300320 11093374041633 :=
  .step 987840 row32_339 row32_387 (by decide +kernel)

private theorem row32_389 : Good 32 1 18 378548421217 6665590250528 :=
  .step 981082 (.zero _ _) row32_346 (by decide +kernel)

private theorem row32_390 : Good 32 1 19 359307573480 6684162430806 :=
  .step 982853 (.zero _ _) row32_389 (by decide +kernel)

private theorem row32_391 : Good 32 1 17 398715978230 6624482485950 :=
  .step 979164 (.zero _ _) row32_348 (by decide +kernel)

private theorem row32_392 : Good 32 1 18 378414528899 6663205134083 :=
  .step 981041 (.zero _ _) row32_391 (by decide +kernel)

private theorem row32_393 : Good 32 1 16 419989032223 6560992900997 :=
  .step 977168 (.zero _ _) row32_351 (by decide +kernel)

private theorem row32_394 : Good 32 1 17 398564605687 6621940169356 :=
  .step 979120 (.zero _ _) row32_393 (by decide +kernel)

private theorem row32_395 : Good 32 1 15 442434705494 6472921610833 :=
  .step 974987 (.zero _ _) row32_352 (by decide +kernel)

private theorem row32_396 : Good 32 1 16 419821470424 6558349074312 :=
  .step 977121 (.zero _ _) row32_395 (by decide +kernel)

private theorem row32_397 : Good 32 1 14 466111902557 6357708187803 :=
  .step 972644 (.zero _ _) row32_353 (by decide +kernel)

private theorem row32_398 : Good 32 1 15 442237847068 6470015389301 :=
  .step 974936 (.zero _ _) row32_397 (by decide +kernel)

private theorem row32_399 : Good 32 1 11 545548205459 5825058940639 :=
  .step 964547 (.zero _ _) row32_309 (by decide +kernel)

private theorem row32_400 : Good 32 1 12 517399594262 6034601279952 :=
  .step 967421 (.zero _ _) row32_399 (by decide +kernel)

private theorem row32_401 : Good 32 1 13 490773606914 6208685345625 :=
  .step 970112 (.zero _ _) row32_400 (by decide +kernel)

private theorem row32_402 : Good 32 1 12 516974332528 6029614897109 :=
  .step 967357 (.zero _ _) row32_365 (by decide +kernel)

private theorem row32_403 : Good 32 1 11 544393401454 5812673976960 :=
  .step 964406 (.zero _ _) row32_366 (by decide +kernel)

private theorem row32_404 : Good 32 2 1 942632666118 896023384800 :=
  .step 864817 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_405 : Good 32 2 2 890794791392 1699456199789 :=
  .step 904434 (.zero _ _) row32_404 (by decide +kernel)

private theorem row32_406 : Good 32 2 3 842635776651 2418261384622 :=
  .step 920892 (.zero _ _) row32_405 (by decide +kernel)

private theorem row32_407 : Good 32 2 4 797558325116 3059406634477 :=
  .step 931214 (.zero _ _) row32_406 (by decide +kernel)

private theorem row32_408 : Good 32 2 5 755229248434 3629278456114 :=
  .step 939045 (.zero _ _) row32_407 (by decide +kernel)

private theorem row32_409 : Good 32 2 6 715396475863 4133687864887 :=
  .step 945263 (.zero _ _) row32_408 (by decide +kernel)

private theorem row32_410 : Good 32 2 7 677858841582 4577977321169 :=
  .step 950427 (.zero _ _) row32_409 (by decide +kernel)

private theorem row32_411 : Good 32 2 8 642446856361 4967072000462 :=
  .step 954846 (.zero _ _) row32_410 (by decide +kernel)

private theorem row32_412 : Good 32 2 9 609013056007 5305520317463 :=
  .step 958710 (.zero _ _) row32_411 (by decide +kernel)

private theorem row32_413 : Good 32 2 10 577426509947 5597527934703 :=
  .step 962146 (.zero _ _) row32_412 (by decide +kernel)

private theorem row32_414 : Good 32 2 11 575718563423 6155742066557 :=
  .step 965307 row32_403 row32_413 (by decide +kernel)

private theorem row32_415 : Good 32 2 12 572689605343 6694511052604 :=
  .step 968116 row32_402 row32_414 (by decide +kernel)

private theorem row32_416 : Good 32 2 13 568476501660 7211817456927 :=
  .step 970692 row32_401 row32_415 (by decide +kernel)

private theorem row32_417 : Good 32 2 14 563224178314 7706261785310 :=
  .step 973126 row32_397 row32_416 (by decide +kernel)

private theorem row32_418 : Good 32 2 15 557029720653 8176274146134 :=
  .step 975336 row32_398 row32_417 (by decide +kernel)

private theorem row32_419 : Good 32 2 16 550019103209 8621105728829 :=
  .step 977447 row32_396 row32_418 (by decide +kernel)

private theorem row32_420 : Good 32 2 17 542295094744 9040095247901 :=
  .step 979383 row32_394 row32_419 (by decide +kernel)

private theorem row32_421 : Good 32 2 18 533952439121 9432830049056 :=
  .step 981247 row32_392 row32_420 (by decide +kernel)

private theorem row32_422 : Good 32 2 19 525076932289 9799092306887 :=
  .step 983009 row32_390 row32_421 (by decide +kernel)

private theorem row32_423 : Good 32 1 17 398404657431 6619257680295 :=
  .step 979075 (.zero _ _) row32_396 (by decide +kernel)

private theorem row32_424 : Good 32 1 16 419633641907 6555389888103 :=
  .step 977074 (.zero _ _) row32_398 (by decide +kernel)

private theorem row32_425 : Good 32 1 13 491080660761 6212596150368 :=
  .step 970170 (.zero _ _) row32_354 (by decide +kernel)

private theorem row32_426 : Good 32 1 14 465870134268 6354384097236 :=
  .step 972589 (.zero _ _) row32_425 (by decide +kernel)

private theorem row32_427 : Good 32 1 15 442007300917 6466617252689 :=
  .step 974886 (.zero _ _) row32_426 (by decide +kernel)

private theorem row32_428 : Good 32 1 14 465577516475 6350367750901 :=
  .step 972535 (.zero _ _) row32_401 (by decide +kernel)

private theorem row32_429 : Good 32 1 13 490368694820 6203537683335 :=
  .step 970053 (.zero _ _) row32_402 (by decide +kernel)

private theorem row32_430 : Good 32 1 10 574100756844 5564871569193 :=
  .step 961147 (.zero _ _) row32_310 (by decide +kernel)

private theorem row32_431 : Good 32 1 11 544389063046 5812627569490 :=
  .step 964336 (.zero _ _) row32_430 (by decide +kernel)

private theorem row32_432 : Good 32 1 12 516296734906 6021686162645 :=
  .step 967293 (.zero _ _) row32_431 (by decide +kernel)

private theorem row32_433 : Good 32 2 1 942499168969 895858050602 :=
  .step 862687 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_434 : Good 32 2 2 890640621989 1699117566300 :=
  .step 903917 (.zero _ _) row32_433 (by decide +kernel)

private theorem row32_435 : Good 32 2 3 842475346920 2417754300311 :=
  .step 920597 (.zero _ _) row32_434 (by decide +kernel)

private theorem row32_436 : Good 32 2 4 797396901606 3058740314757 :=
  .step 931005 (.zero _ _) row32_435 (by decide +kernel)

private theorem row32_437 : Good 32 2 5 755069520301 3628464088737 :=
  .step 938884 (.zero _ _) row32_436 (by decide +kernel)

private theorem row32_438 : Good 32 2 6 715239943528 4132737368201 :=
  .step 945132 (.zero _ _) row32_437 (by decide +kernel)

private theorem row32_439 : Good 32 2 7 677706369147 4576902602155 :=
  .step 950316 (.zero _ _) row32_438 (by decide +kernel)

private theorem row32_440 : Good 32 2 8 642298975348 4965884904330 :=
  .step 954750 (.zero _ _) row32_439 (by decide +kernel)

private theorem row32_441 : Good 32 2 9 608870094385 5304232483308 :=
  .step 958626 (.zero _ _) row32_440 (by decide +kernel)

private theorem row32_442 : Good 32 2 10 577288597808 5596150048141 :=
  .step 962070 (.zero _ _) row32_441 (by decide +kernel)

private theorem row32_443 : Good 32 2 11 547436403589 5845527697989 :=
  .step 965170 (.zero _ _) row32_442 (by decide +kernel)

private theorem row32_444 : Good 32 2 12 545830687225 6373414489429 :=
  .step 968053 row32_432 row32_443 (by decide +kernel)

private theorem row32_445 : Good 32 2 13 542978007100 6881793915743 :=
  .step 970635 row32_429 row32_444 (by decide +kernel)

private theorem row32_446 : Good 32 2 14 539006180685 7368851050694 :=
  .step 973020 row32_428 row32_445 (by decide +kernel)

private theorem row32_447 : Good 32 2 15 534039630542 7833195381246 :=
  .step 975286 row32_427 row32_446 (by decide +kernel)

private theorem row32_448 : Good 32 2 16 528193560513 8273757372599 :=
  .step 977354 row32_424 row32_447 (by decide +kernel)

private theorem row32_449 : Good 32 2 17 521574190699 8689751889983 :=
  .step 979339 row32_423 row32_448 (by decide +kernel)

private theorem row32_450 : Good 32 1 15 441728511098 6462514588164 :=
  .step 974836 (.zero _ _) row32_428 (by decide +kernel)

private theorem row32_451 : Good 32 1 14 465192066218 6345086294178 :=
  .step 972481 (.zero _ _) row32_429 (by decide +kernel)

private theorem row32_452 : Good 32 1 13 489722903017 6195343390501 :=
  .step 969935 (.zero _ _) row32_432 (by decide +kernel)

private theorem row32_453 : Good 32 2 1 942194580441 895491371820 :=
  .step 857864 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_454 : Good 32 2 2 890295117448 1698370637280 :=
  .step 902854 (.zero _ _) row32_453 (by decide +kernel)

private theorem row32_455 : Good 32 2 3 842118875665 2416639986538 :=
  .step 919998 (.zero _ _) row32_454 (by decide +kernel)

private theorem row32_456 : Good 32 2 4 797040210277 3057280421670 :=
  .step 930584 (.zero _ _) row32_455 (by decide +kernel)

private theorem row32_457 : Good 32 2 5 754717933088 3626683838162 :=
  .step 938560 (.zero _ _) row32_456 (by decide +kernel)

private theorem row32_458 : Good 32 2 6 714896365924 4130663148027 :=
  .step 944868 (.zero _ _) row32_457 (by decide +kernel)

private theorem row32_459 : Good 32 2 7 677372478196 4574560877335 :=
  .step 950093 (.zero _ _) row32_458 (by decide +kernel)

private theorem row32_460 : Good 32 2 8 641975747327 4963301623802 :=
  .step 954557 (.zero _ _) row32_459 (by decide +kernel)

private theorem row32_461 : Good 32 2 9 608558071221 5301432714959 :=
  .step 958456 (.zero _ _) row32_460 (by decide +kernel)

private theorem row32_462 : Good 32 2 10 576988029860 5593157684169 :=
  .step 961918 (.zero _ _) row32_461 (by decide +kernel)

private theorem row32_463 : Good 32 2 11 547147361654 5842365520385 :=
  .step 965033 (.zero _ _) row32_462 (by decide +kernel)

private theorem row32_464 : Good 32 2 12 518930263745 6052676249180 :=
  .step 967928 (.zero _ _) row32_463 (by decide +kernel)

private theorem row32_465 : Good 32 2 13 517427816750 6551913870105 :=
  .step 970519 row32_452 row32_464 (by decide +kernel)

private theorem row32_466 : Good 32 2 14 514747184419 7031641780283 :=
  .step 972966 row32_451 row32_465 (by decide +kernel)

private theorem row32_467 : Good 32 2 15 511008293914 7490235478512 :=
  .step 975237 row32_450 row32_466 (by decide +kernel)

private theorem row32_468 : Good 32 1 14 464578106259 6336688708020 :=
  .step 972427 (.zero _ _) row32_452 (by decide +kernel)

private theorem row32_469 : Good 32 2 1 942018374029 895285166008 :=
  .step 855097 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_470 : Good 32 2 2 890098894058 1697953055490 :=
  .step 902307 (.zero _ _) row32_469 (by decide +kernel)

private theorem row32_471 : Good 32 2 3 841918211344 2416019541992 :=
  .step 919694 (.zero _ _) row32_470 (by decide +kernel)

private theorem row32_472 : Good 32 2 4 796840522071 3056469934948 :=
  .step 930371 (.zero _ _) row32_471 (by decide +kernel)

private theorem row32_473 : Good 32 2 5 754521846247 3625697672378 :=
  .step 938396 (.zero _ _) row32_472 (by decide +kernel)

private theorem row32_474 : Good 32 2 6 714705316440 4129516322529 :=
  .step 944735 (.zero _ _) row32_473 (by decide +kernel)

private theorem row32_475 : Good 32 2 7 677187266022 4573268285124 :=
  .step 949981 (.zero _ _) row32_474 (by decide +kernel)

private theorem row32_476 : Good 32 2 8 641796805215 4961877677725 :=
  .step 954460 (.zero _ _) row32_475 (by decide +kernel)

private theorem row32_477 : Good 32 2 9 608385601983 5299891128878 :=
  .step 958370 (.zero _ _) row32_476 (by decide +kernel)

private theorem row32_478 : Good 32 2 10 576822143352 5591511921456 :=
  .step 961842 (.zero _ _) row32_477 (by decide +kernel)

private theorem row32_479 : Good 32 2 11 546988031643 5840627950456 :=
  .step 964964 (.zero _ _) row32_478 (by decide +kernel)

private theorem row32_480 : Good 32 2 12 518777409123 6050858530089 :=
  .step 967865 (.zero _ _) row32_479 (by decide +kernel)

private theorem row32_481 : Good 32 2 13 492089624726 6225513333833 :=
  .step 970461 (.zero _ _) row32_480 (by decide +kernel)

private theorem row32_482 : Good 32 2 14 490677716666 6697772988571 :=
  .step 972913 row32_468 row32_481 (by decide +kernel)

private theorem row32_483 : Good 32 2 1 941597790994 894807632245 :=
  .step 848560 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_484 : Good 32 2 2 889640281091 1696993069717 :=
  .step 901182 (.zero _ _) row32_483 (by decide +kernel)

private theorem row32_485 : Good 32 2 3 841438269566 2414552763382 :=
  .step 918763 (.zero _ _) row32_484 (by decide +kernel)

private theorem row32_486 : Good 32 2 4 796366515341 3054563042347 :=
  .step 929940 (.zero _ _) row32_485 (by decide +kernel)

private theorem row32_487 : Good 32 2 5 754058925200 3623386168139 :=
  .step 938066 (.zero _ _) row32_486 (by decide +kernel)

private theorem row32_488 : Good 32 2 6 714250778861 4126804340672 :=
  .step 944333 (.zero _ _) row32_487 (by decide +kernel)

private theorem row32_489 : Good 32 2 7 676743944860 4570190581048 :=
  .step 949643 (.zero _ _) row32_488 (by decide +kernel)

private theorem row32_490 : Good 32 2 8 641366394942 4958468517731 :=
  .step 954168 (.zero _ _) row32_489 (by decide +kernel)

private theorem row32_491 : Good 32 2 9 607971950064 5296209043077 :=
  .step 958199 (.zero _ _) row32_490 (by decide +kernel)

private theorem row32_492 : Good 32 2 10 576425194184 5587588449857 :=
  .step 961689 (.zero _ _) row32_491 (by decide +kernel)

private theorem row32_493 : Good 32 2 11 546607540298 5836492577864 :=
  .step 964825 (.zero _ _) row32_492 (by decide +kernel)

private theorem row32_494 : Good 32 2 12 518413060268 6046539247206 :=
  .step 967739 (.zero _ _) row32_493 (by decide +kernel)

private theorem row32_495 : Good 32 2 1 941339832254 894523366183 :=
  .step 844597 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_496 : Good 32 2 2 889365005918 1696426101948 :=
  .step 900603 (.zero _ _) row32_495 (by decide +kernel)

private theorem row32_497 : Good 32 2 3 841162178938 2413718490421 :=
  .step 918446 (.zero _ _) row32_496 (by decide +kernel)

private theorem row32_498 : Good 32 2 4 796095214682 3053480989920 :=
  .step 929722 (.zero _ _) row32_497 (by decide +kernel)

private theorem row32_499 : Good 32 2 5 753794949822 3622077208329 :=
  .step 937900 (.zero _ _) row32_498 (by decide +kernel)

private theorem row32_500 : Good 32 2 6 713995349920 4125289266598 :=
  .step 944198 (.zero _ _) row32_499 (by decide +kernel)

private theorem row32_501 : Good 32 2 7 676497701420 4568489745706 :=
  .step 949530 (.zero _ _) row32_500 (by decide +kernel)

private theorem row32_502 : Good 32 2 8 641129581487 4956601185874 :=
  .step 954070 (.zero _ _) row32_501 (by decide +kernel)

private theorem row32_503 : Good 32 2 9 607744626587 5294193623585 :=
  .step 958113 (.zero _ _) row32_502 (by decide +kernel)

private theorem row32_504 : Good 32 2 10 576207272091 5585442251948 :=
  .step 961612 (.zero _ _) row32_503 (by decide +kernel)

private theorem row32_505 : Good 32 2 11 546398869513 5834232076379 :=
  .step 964756 (.zero _ _) row32_504 (by decide +kernel)

private theorem row32_506 : Good 32 2 1 941034961432 894194348470 :=
  .step 839958 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_507 : Good 32 2 2 889044734489 1695773773564 :=
  .step 900012 (.zero _ _) row32_506 (by decide +kernel)

private theorem row32_508 : Good 32 2 3 840843332463 2412762308078 :=
  .step 918125 (.zero _ _) row32_507 (by decide +kernel)

private theorem row32_509 : Good 32 2 4 795783405663 3052244526190 :=
  .step 929503 (.zero _ _) row32_508 (by decide +kernel)

private theorem row32_510 : Good 32 2 5 753492578597 3620584820653 :=
  .step 937733 (.zero _ _) row32_509 (by decide +kernel)

private theorem row32_511 : Good 32 2 6 713703515062 4123564981636 :=
  .step 944062 (.zero _ _) row32_510 (by decide +kernel)

private theorem row32_512 : Good 32 2 7 676216928908 4566556898842 :=
  .step 949416 (.zero _ _) row32_511 (by decide +kernel)

private theorem row32_513 : Good 32 2 8 640860046194 4954482068434 :=
  .step 953972 (.zero _ _) row32_512 (by decide +kernel)

private theorem row32_514 : Good 32 2 9 607486286926 5291909209176 :=
  .step 958027 (.zero _ _) row32_513 (by decide +kernel)

private theorem row32_515 : Good 32 2 10 575959944869 5583012205297 :=
  .step 961535 (.zero _ _) row32_514 (by decide +kernel)

private theorem row32_516 : Good 32 2 1 940185785343 893308172981 :=
  .step 827286 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_517 : Good 32 2 2 888175921942 1694035136240 :=
  .step 898793 (.zero _ _) row32_516 (by decide +kernel)

private theorem row32_518 : Good 32 2 3 839989309918 2410231599516 :=
  .step 917474 (.zero _ _) row32_517 (by decide +kernel)

private theorem row32_519 : Good 32 2 4 794954790255 3048988272116 :=
  .step 929059 (.zero _ _) row32_518 (by decide +kernel)

private theorem row32_520 : Good 32 2 5 752693618250 3616670087464 :=
  .step 937396 (.zero _ _) row32_519 (by decide +kernel)

private theorem row32_521 : Good 32 2 6 712935854882 4119056847166 :=
  .step 943789 (.zero _ _) row32_520 (by decide +kernel)

private theorem row32_522 : Good 32 2 7 675480992321 4561517111673 :=
  .step 949186 (.zero _ _) row32_521 (by decide +kernel)

private theorem row32_523 : Good 32 2 8 640155640476 4948969268814 :=
  .step 953774 (.zero _ _) row32_522 (by decide +kernel)

private theorem row32_524 : Good 32 2 9 606812856736 5285978546800 :=
  .step 957854 (.zero _ _) row32_523 (by decide +kernel)

private theorem row32_525 : Good 32 2 1 938435222834 891564189292 :=
  .step 802266 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_526 : Good 32 2 2 886452700645 1690668463755 :=
  .step 897521 (.zero _ _) row32_525 (by decide +kernel)

private theorem row32_527 : Good 32 2 3 838326489959 2405383116766 :=
  .step 916807 (.zero _ _) row32_526 (by decide +kernel)

private theorem row32_528 : Good 32 2 4 793350102489 3042759000523 :=
  .step 928382 (.zero _ _) row32_527 (by decide +kernel)

private theorem row32_529 : Good 32 2 5 751152415620 3609192741274 :=
  .step 936884 (.zero _ _) row32_528 (by decide +kernel)

private theorem row32_530 : Good 32 2 6 711465066514 4110490459075 :=
  .step 943513 (.zero _ _) row32_529 (by decide +kernel)

private theorem row32_531 : Good 32 2 7 674078852876 4551982785282 :=
  .step 948955 (.zero _ _) row32_530 (by decide +kernel)

private theorem row32_532 : Good 32 2 8 638819856260 4938579777528 :=
  .step 953575 (.zero _ _) row32_531 (by decide +kernel)

private theorem row32_533 : Good 32 3 1 943174075649 896729220224 :=
  .step 873558 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_534 : Good 32 3 2 891439350022 1700914407833 :=
  .step 906893 (.zero _ _) row32_533 (by decide +kernel)

private theorem row32_535 : Good 32 3 3 843316324299 2420457654983 :=
  .step 922325 (.zero _ _) row32_534 (by decide +kernel)

private theorem row32_536 : Good 32 3 4 798249281126 3062304848073 :=
  .step 932236 (.zero _ _) row32_535 (by decide +kernel)

private theorem row32_537 : Good 32 3 5 755917341404 3632832782559 :=
  .step 939837 (.zero _ _) row32_536 (by decide +kernel)

private theorem row32_538 : Good 32 3 6 716074109964 4137848185834 :=
  .step 945910 (.zero _ _) row32_537 (by decide +kernel)

private theorem row32_539 : Good 32 3 7 678521398180 4582692145304 :=
  .step 950974 (.zero _ _) row32_538 (by decide +kernel)

private theorem row32_540 : Good 32 3 8 676448329583 5243568598407 :=
  .step 955321 row32_532 row32_539 (by decide +kernel)

private theorem row32_541 : Good 32 3 9 672825910069 5885779029230 :=
  .step 959130 row32_524 row32_540 (by decide +kernel)

private theorem row32_542 : Good 32 3 10 667804170312 6506463249210 :=
  .step 962596 row32_515 row32_541 (by decide +kernel)

private theorem row32_543 : Good 32 3 11 661529116701 7103252085702 :=
  .step 965647 row32_505 row32_542 (by decide +kernel)

private theorem row32_544 : Good 32 3 12 654152036134 7674371227867 :=
  .step 968426 row32_494 row32_543 (by decide +kernel)

private theorem row32_545 : Good 32 3 13 645819634963 8218547353409 :=
  .step 971035 row32_481 row32_544 (by decide +kernel)

private theorem row32_546 : Good 32 3 14 637861365536 8751666535852 :=
  .step 973391 row32_482 row32_545 (by decide +kernel)

private theorem row32_547 : Good 32 3 15 631368093031 9291191348940 :=
  .step 975583 row32_467 row32_546 (by decide +kernel)

private theorem row32_548 : Good 32 3 16 626097600875 9837543688825 :=
  .step 977678 row32_448 row32_547 (by decide +kernel)

private theorem row32_549 : Good 32 3 17 620768145521 10372501822890 :=
  .step 979600 row32_449 row32_548 (by decide +kernel)

private theorem row32_550 : Good 32 3 18 616349505306 10913356142982 :=
  .step 981453 row32_421 row32_549 (by decide +kernel)

private theorem row32_551 : Good 32 3 19 611711873265 11441331366515 :=
  .step 983203 row32_422 row32_550 (by decide +kernel)

private theorem row32_552 : Good 32 3 20 607751973424 11973721186989 :=
  .step 984862 row32_386 row32_551 (by decide +kernel)

private theorem row32_553 : Good 32 3 21 603460911234 12491355186641 :=
  .step 986438 row32_387 row32_552 (by decide +kernel)

private theorem row32_554 : Good 32 3 22 598842168960 12993328960122 :=
  .step 987907 row32_388 row32_553 (by decide +kernel)

private theorem row32_555 : Good 32 3 23 594675564911 13496604498166 :=
  .step 989343 row32_333 row32_554 (by decide +kernel)

private theorem row32_556 : Good 32 3 24 590117121835 13982279860069 :=
  .step 990718 row32_334 row32_555 (by decide +kernel)

private theorem row32_557 : Good 32 3 25 585183172521 14449594537728 :=
  .step 992036 row32_335 row32_556 (by decide +kernel)

private theorem row32_558 : Good 32 3 26 579891301161 14897882375050 :=
  .step 993302 row32_336 row32_557 (by decide +kernel)

private theorem row32_559 : Good 32 3 27 574259744831 15326561995574 :=
  .step 994519 row32_337 row32_558 (by decide +kernel)

private theorem row32_560 : Good 32 3 28 568307368748 15735139726194 :=
  .step 995693 row32_338 row32_559 (by decide +kernel)

private theorem row32_561 : Good 32 3 29 562622783650 16139715699764 :=
  .step 996825 row32_258 row32_560 (by decide +kernel)

private theorem row32_562 : Good 32 3 30 556598693947 16522867482724 :=
  .step 997918 row32_259 row32_561 (by decide +kernel)

private theorem row32_563 : Good 32 3 31 550259169972 16884314351722 :=
  .step 998976 row32_260 row32_562 (by decide +kernel)

private theorem row32_564 : Good 32 1 26 250367515317 6405610863999 :=
  .step 993245 (.zero _ _) row32_265 (by decide +kernel)

private theorem row32_565 : Good 32 1 27 237782966849 6321233937764 :=
  .step 994465 (.zero _ _) row32_564 (by decide +kernel)

private theorem row32_566 : Good 32 1 24 277551688109 6546714117704 :=
  .step 990626 (.zero _ _) row32_268 (by decide +kernel)

private theorem row32_567 : Good 32 1 25 263567130226 6480024114362 :=
  .step 991948 (.zero _ _) row32_566 (by decide +kernel)

private theorem row32_568 : Good 32 2 25 492180996562 12137418637398 :=
  .step 991977 row32_567 row32_334 (by decide +kernel)

private theorem row32_569 : Good 32 2 26 480012232498 12316146114475 :=
  .step 993245 row32_564 row32_568 (by decide +kernel)

private theorem row32_570 : Good 32 2 27 467836747471 12470529843555 :=
  .step 994465 row32_565 row32_569 (by decide +kernel)

private theorem row32_571 : Good 32 1 23 292221666132 6601070275488 :=
  .step 989215 (.zero _ _) row32_339 (by decide +kernel)

private theorem row32_572 : Good 32 1 24 277478859534 6544972622858 :=
  .step 990595 (.zero _ _) row32_571 (by decide +kernel)

private theorem row32_573 : Good 32 1 25 263497569611 6478291295190 :=
  .step 991918 (.zero _ _) row32_572 (by decide +kernel)

private theorem row32_574 : Good 32 1 22 307686798716 6643474890151 :=
  .step 987740 (.zero _ _) row32_340 (by decide +kernel)

private theorem row32_575 : Good 32 1 23 292142725552 6599263294887 :=
  .step 989183 (.zero _ _) row32_574 (by decide +kernel)

private theorem row32_576 : Good 32 1 21 323990947538 6672499635159 :=
  .step 986193 (.zero _ _) row32_342 (by decide +kernel)

private theorem row32_577 : Good 32 1 19 359419709971 6686274280187 :=
  .step 982892 (.zero _ _) row32_344 (by decide +kernel)

private theorem row32_578 : Good 32 1 20 341181307544 6686615638817 :=
  .step 984566 (.zero _ _) row32_577 (by decide +kernel)

private theorem row32_579 : Good 32 2 19 543928684741 10155982604377 :=
  .step 983048 row32_577 row32_384 (by decide +kernel)

private theorem row32_580 : Good 32 2 20 533641934784 10495443421385 :=
  .step 984714 row32_578 row32_579 (by decide +kernel)

private theorem row32_581 : Good 32 2 21 523021135540 10807654771621 :=
  .step 986298 row32_576 row32_580 (by decide +kernel)

private theorem row32_582 : Good 32 2 22 512128242506 11092955947920 :=
  .step 987807 row32_574 row32_581 (by decide +kernel)

private theorem row32_583 : Good 32 2 23 501015456213 11351705856859 :=
  .step 989248 row32_575 row32_582 (by decide +kernel)

private theorem row32_584 : Good 32 2 24 489738199020 11584546194714 :=
  .step 990626 row32_572 row32_583 (by decide +kernel)

private theorem row32_585 : Good 32 2 25 478338970289 11792016199022 :=
  .step 991948 row32_573 row32_584 (by decide +kernel)

private theorem row32_586 : Good 32 2 23 501037880276 11352220168839 :=
  .step 989280 row32_571 row32_388 (by decide +kernel)

private theorem row32_587 : Good 32 2 24 489763500968 11585151818625 :=
  .step 990657 row32_566 row32_586 (by decide +kernel)

private theorem row32_588 : Good 32 1 21 323894911363 6670497426729 :=
  .step 986157 (.zero _ _) row32_578 (by decide +kernel)

private theorem row32_589 : Good 32 1 20 341074210870 6684492074037 :=
  .step 984529 (.zero _ _) row32_390 (by decide +kernel)

private theorem row32_590 : Good 32 2 20 515740892892 10138727269949 :=
  .step 984677 row32_589 row32_422 (by decide +kernel)

private theorem row32_591 : Good 32 2 21 506021757642 10451967324777 :=
  .step 986263 row32_588 row32_590 (by decide +kernel)

private theorem row32_592 : Good 32 1 19 359179743612 6681758146547 :=
  .step 982813 (.zero _ _) row32_392 (by decide +kernel)

private theorem row32_593 : Good 32 1 18 378270058831 6660635167224 :=
  .step 981000 (.zero _ _) row32_394 (by decide +kernel)

private theorem row32_594 : Good 32 2 18 514278728739 9080637460590 :=
  .step 981206 row32_593 row32_449 (by decide +kernel)

private theorem row32_595 : Good 32 2 19 506396252846 9446091834831 :=
  .step 982970 row32_592 row32_594 (by decide +kernel)

private theorem row32_596 : Good 32 1 18 378117430655 6657923759617 :=
  .step 980958 (.zero _ _) row32_423 (by decide +kernel)

private theorem row32_597 : Good 32 1 17 398225497806 6616257209912 :=
  .step 979031 (.zero _ _) row32_424 (by decide +kernel)

private theorem row32_598 : Good 32 1 16 419413848456 6551932273944 :=
  .step 977027 (.zero _ _) row32_427 (by decide +kernel)

private theorem row32_599 : Good 32 2 16 506327669549 7926464815856 :=
  .step 977308 row32_598 row32_467 (by decide +kernel)

private theorem row32_600 : Good 32 2 17 500814110636 8339409408654 :=
  .step 979295 row32_597 row32_599 (by decide +kernel)

private theorem row32_601 : Good 32 2 18 494567504552 8728403591660 :=
  .step 981165 row32_596 row32_600 (by decide +kernel)

private theorem row32_602 : Good 32 1 15 440777955681 6448562827598 :=
  .step 974735 (.zero _ _) row32_468 (by decide +kernel)

private theorem row32_603 : Good 32 2 15 488122371753 7150113343340 :=
  .step 975137 row32_602 row32_482 (by decide +kernel)

private theorem row32_604 : Good 32 2 1 941821289196 895059010936 :=
  .step 852022 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_605 : Good 32 2 2 889882376469 1697497224894 :=
  .step 901750 (.zero _ _) row32_604 (by decide +kernel)

private theorem row32_606 : Good 32 2 3 841682778600 2415297189624 :=
  .step 919076 (.zero _ _) row32_605 (by decide +kernel)

private theorem row32_607 : Good 32 2 4 796607836100 3055531054103 :=
  .step 930156 (.zero _ _) row32_606 (by decide +kernel)

private theorem row32_608 : Good 32 2 5 754294515571 3624559798169 :=
  .step 938232 (.zero _ _) row32_607 (by decide +kernel)

private theorem row32_609 : Good 32 2 6 714484673439 4128197134686 :=
  .step 944602 (.zero _ _) row32_608 (by decide +kernel)

private theorem row32_610 : Good 32 2 7 676974015304 4571785130412 :=
  .step 949869 (.zero _ _) row32_609 (by decide +kernel)

private theorem row32_611 : Good 32 2 8 641591291229 4960247227699 :=
  .step 954363 (.zero _ _) row32_610 (by decide +kernel)

private theorem row32_612 : Good 32 2 9 608187978433 5298129468137 :=
  .step 958285 (.zero _ _) row32_611 (by decide +kernel)

private theorem row32_613 : Good 32 2 10 576632377530 5589633830669 :=
  .step 961765 (.zero _ _) row32_612 (by decide +kernel)

private theorem row32_614 : Good 32 2 11 546806058365 5838647838561 :=
  .step 964895 (.zero _ _) row32_613 (by decide +kernel)

private theorem row32_615 : Good 32 2 12 518603079921 6048789654323 :=
  .step 967802 (.zero _ _) row32_614 (by decide +kernel)

private theorem row32_616 : Good 32 2 13 491922751117 6223368105710 :=
  .step 970403 (.zero _ _) row32_615 (by decide +kernel)

private theorem row32_617 : Good 32 2 14 466675643398 6365484896588 :=
  .step 972859 (.zero _ _) row32_616 (by decide +kernel)

private theorem row32_618 : Good 32 2 12 518213385041 6044179265322 :=
  .step 967675 (.zero _ _) row32_505 (by decide +kernel)

private theorem row32_619 : Good 32 2 13 491550081384 6218591036559 :=
  .step 970287 (.zero _ _) row32_618 (by decide +kernel)

private theorem row32_620 : Good 32 2 11 546162286855 5831674714490 :=
  .step 964686 (.zero _ _) row32_515 (by decide +kernel)

private theorem row32_621 : Good 32 2 12 517987266583 6041512020395 :=
  .step 967612 (.zero _ _) row32_620 (by decide +kernel)

private theorem row32_622 : Good 32 2 1 940662820035 893801217579 :=
  .step 834360 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_623 : Good 32 2 2 888660236772 1694999420724 :=
  .step 899409 (.zero _ _) row32_622 (by decide +kernel)

private theorem row32_624 : Good 32 2 3 840463594961 2411632207462 :=
  .step 917801 (.zero _ _) row32_623 (by decide +kernel)

private theorem row32_625 : Good 32 2 4 795413880812 3050787676470 :=
  .step 929282 (.zero _ _) row32_624 (by decide +kernel)

private theorem row32_626 : Good 32 2 5 753135519773 3618830747904 :=
  .step 937565 (.zero _ _) row32_625 (by decide +kernel)

private theorem row32_627 : Good 32 2 6 713359883719 4121542593843 :=
  .step 943926 (.zero _ _) row32_626 (by decide +kernel)

private theorem row32_628 : Good 32 2 7 675887045898 4564293601548 :=
  .step 949301 (.zero _ _) row32_627 (by decide +kernel)

private theorem row32_629 : Good 32 2 8 640543935533 4952004089912 :=
  .step 953873 (.zero _ _) row32_628 (by decide +kernel)

private theorem row32_630 : Good 32 2 9 607183766481 5289241141917 :=
  .step 957940 (.zero _ _) row32_629 (by decide +kernel)

private theorem row32_631 : Good 32 2 10 575670700458 5580177042077 :=
  .step 961457 (.zero _ _) row32_630 (by decide +kernel)

private theorem row32_632 : Good 32 2 11 545885986528 5828694458489 :=
  .step 964617 (.zero _ _) row32_631 (by decide +kernel)

private theorem row32_633 : Good 32 2 10 575316649553 5576714902703 :=
  .step 961380 (.zero _ _) row32_524 (by decide +kernel)

private theorem row32_634 : Good 32 2 9 605538018062 5274813363236 :=
  .step 957592 (.zero _ _) row32_532 (by decide +kernel)

private theorem row32_635 : Good 32 3 1 942978419612 896466951020 :=
  .step 870380 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_636 : Good 32 3 2 891202678622 1700370350226 :=
  .step 905934 (.zero _ _) row32_635 (by decide +kernel)

private theorem row32_637 : Good 32 3 3 843064532571 2419635890730 :=
  .step 921760 (.zero _ _) row32_636 (by decide +kernel)

private theorem row32_638 : Good 32 3 4 797992410529 3061218049697 :=
  .step 931831 (.zero _ _) row32_637 (by decide +kernel)

private theorem row32_639 : Good 32 3 5 755660657214 3631497534979 :=
  .step 939522 (.zero _ _) row32_638 (by decide +kernel)

private theorem row32_640 : Good 32 3 6 715820701377 4136283147993 :=
  .step 945653 (.zero _ _) row32_639 (by decide +kernel)

private theorem row32_641 : Good 32 3 7 678273123006 4580916330528 :=
  .step 950756 (.zero _ _) row32_640 (by decide +kernel)

private theorem row32_642 : Good 32 3 8 642849551280 4970323001291 :=
  .step 955132 (.zero _ _) row32_641 (by decide +kernel)

private theorem row32_643 : Good 32 3 9 640908294429 5594892864123 :=
  .step 958963 row32_634 row32_642 (by decide +kernel)

private theorem row32_644 : Good 32 3 10 637507383497 6200565222938 :=
  .step 962447 row32_633 row32_643 (by decide +kernel)

private theorem row32_645 : Good 32 3 11 632771137168 6784567801377 :=
  .step 965512 row32_632 row32_644 (by decide +kernel)

private theorem row32_646 : Good 32 3 12 626853752853 7344931472436 :=
  .step 968302 row32_621 row32_645 (by decide +kernel)

private theorem row32_647 : Good 32 3 13 619895983798 7880081668842 :=
  .step 970864 row32_619 row32_646 (by decide +kernel)

private theorem row32_648 : Good 32 3 14 612035480568 8388925099761 :=
  .step 973286 row32_617 row32_647 (by decide +kernel)

private theorem row32_649 : Good 32 3 15 605692394684 8905119890946 :=
  .step 975534 row32_603 row32_648 (by decide +kernel)

private theorem row32_650 : Good 32 3 16 600616293303 9429110736737 :=
  .step 977632 row32_599 row32_649 (by decide +kernel)

private theorem row32_651 : Good 32 3 17 595527352615 9942872984155 :=
  .step 979557 row32_600 row32_650 (by decide +kernel)

private theorem row32_652 : Good 32 3 18 590388413581 10445693115300 :=
  .step 981371 row32_601 row32_651 (by decide +kernel)

private theorem row32_653 : Good 32 3 19 586120383690 10954879380143 :=
  .step 983125 row32_595 row32_652 (by decide +kernel)

private theorem row32_654 : Good 32 3 20 582549809352 11469571060622 :=
  .step 984788 row32_590 row32_653 (by decide +kernel)

private theorem row32_655 : Good 32 3 21 578673203165 11970804098464 :=
  .step 986368 row32_591 row32_654 (by decide +kernel)

private theorem row32_656 : Good 32 3 22 575307179549 12475617677332 :=
  .step 987874 row32_582 row32_655 (by decide +kernel)

private theorem row32_657 : Good 32 3 23 571554486472 12964926501533 :=
  .step 989311 row32_583 row32_656 (by decide +kernel)

private theorem row32_658 : Good 32 3 24 567428432553 13437900308263 :=
  .step 990687 row32_587 row32_657 (by decide +kernel)

private theorem row32_659 : Good 32 3 25 562939871964 13893697266799 :=
  .step 992006 row32_585 row32_658 (by decide +kernel)

private theorem row32_660 : Good 32 3 26 558766821485 14348842472754 :=
  .step 993273 row32_569 row32_659 (by decide +kernel)

private theorem row32_661 : Good 32 3 27 554196402610 14785051912335 :=
  .step 994492 row32_570 row32_660 (by decide +kernel)

private theorem row32_662 : Good 32 1 22 307599964958 6641575910110 :=
  .step 987706 (.zero _ _) row32_576 (by decide +kernel)

private theorem row32_663 : Good 32 1 23 292059801235 6597367077968 :=
  .step 989151 (.zero _ _) row32_662 (by decide +kernel)

private theorem row32_664 : Good 32 2 22 495984073785 10739065215261 :=
  .step 987773 row32_662 row32_591 (by decide +kernel)

private theorem row32_665 : Good 32 2 23 485682310870 11000295815297 :=
  .step 989215 row32_663 row32_664 (by decide +kernel)

private theorem row32_666 : Good 32 1 22 307508267544 6639572727875 :=
  .step 987673 (.zero _ _) row32_588 (by decide +kernel)

private theorem row32_667 : Good 32 2 22 495979116495 10738956646839 :=
  .step 987740 row32_666 row32_591 (by decide +kernel)

private theorem row32_668 : Good 32 1 21 323792658613 6668368025075 :=
  .step 986122 (.zero _ _) row32_589 (by decide +kernel)

private theorem row32_669 : Good 32 2 20 498007745650 9785975303498 :=
  .step 984640 row32_589 row32_595 (by decide +kernel)

private theorem row32_670 : Good 32 2 21 489181514181 10100197268441 :=
  .step 986228 row32_668 row32_669 (by decide +kernel)

private theorem row32_671 : Good 32 1 20 340952217581 6682076107036 :=
  .step 984492 (.zero _ _) row32_592 (by decide +kernel)

private theorem row32_672 : Good 32 2 20 498001256207 9785846256482 :=
  .step 984603 row32_671 row32_595 (by decide +kernel)

private theorem row32_673 : Good 32 1 19 359041892719 6679168798068 :=
  .step 982774 (.zero _ _) row32_593 (by decide +kernel)

private theorem row32_674 : Good 32 2 19 487679531692 9093009236677 :=
  .step 982931 row32_673 row32_601 (by decide +kernel)

private theorem row32_675 : Good 32 1 18 377946570010 6654892476178 :=
  .step 980916 (.zero _ _) row32_597 (by decide +kernel)

private theorem row32_676 : Good 32 2 18 494558557779 8728243831699 :=
  .step 981124 row32_675 row32_600 (by decide +kernel)

private theorem row32_677 : Good 32 1 17 398016004788 6612753663392 :=
  .step 978987 (.zero _ _) row32_598 (by decide +kernel)

private theorem row32_678 : Good 32 1 16 419148278434 6547760796520 :=
  .step 976980 (.zero _ _) row32_450 (by decide +kernel)

private theorem row32_679 : Good 32 2 16 484597523130 7581967355117 :=
  .step 977261 row32_678 row32_603 (by decide +kernel)

private theorem row32_680 : Good 32 2 17 480181398552 7991823734360 :=
  .step 979251 row32_677 row32_679 (by decide +kernel)

private theorem row32_681 : Good 32 1 15 441361622500 6457124105743 :=
  .step 974785 (.zero _ _) row32_451 (by decide +kernel)

private theorem row32_682 : Good 32 1 16 418799114470 6542284491539 :=
  .step 976933 (.zero _ _) row32_681 (by decide +kernel)

private theorem row32_683 : Good 32 1 15 440776774148 6448545520827 :=
  .step 974684 (.zero _ _) row32_468 (by decide +kernel)

private theorem row32_684 : Good 32 2 15 465349309117 6812281807708 :=
  .step 975087 row32_683 row32_617 (by decide +kernel)

private theorem row32_685 : Good 32 2 16 462970301725 7239684637617 :=
  .step 977214 row32_682 row32_684 (by decide +kernel)

private theorem row32_686 : Good 32 2 13 491740995168 6221036036308 :=
  .step 970345 (.zero _ _) row32_494 (by decide +kernel)

private theorem row32_687 : Good 32 2 14 466501886733 6363083570728 :=
  .step 972805 (.zero _ _) row32_686 (by decide +kernel)

private theorem row32_688 : Good 32 2 15 442610204741 6475516625388 :=
  .step 975037 (.zero _ _) row32_687 (by decide +kernel)

private theorem row32_689 : Good 32 2 14 466318138947 6360548588130 :=
  .step 972698 (.zero _ _) row32_619 (by decide +kernel)

private theorem row32_690 : Good 32 2 13 491334086006 6215829863963 :=
  .step 970229 (.zero _ _) row32_621 (by decide +kernel)

private theorem row32_691 : Good 32 2 12 517721713944 6038385837052 :=
  .step 967485 (.zero _ _) row32_632 (by decide +kernel)

private theorem row32_692 : Good 32 2 1 939522602308 892637936965 :=
  .step 817637 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_693 : Good 32 2 2 887515042416 1692734501607 :=
  .step 898164 (.zero _ _) row32_692 (by decide +kernel)

private theorem row32_694 : Good 32 2 3 839347801076 2408351917860 :=
  .step 917142 (.zero _ _) row32_693 (by decide +kernel)

private theorem row32_695 : Good 32 2 4 794337404385 3046582682573 :=
  .step 928835 (.zero _ _) row32_694 (by decide +kernel)

private theorem row32_696 : Good 32 2 5 752101801305 3613790146725 :=
  .step 937226 (.zero _ _) row32_695 (by decide +kernel)

private theorem row32_697 : Good 32 2 6 712369795377 4115751632929 :=
  .step 943651 (.zero _ _) row32_696 (by decide +kernel)

private theorem row32_698 : Good 32 2 7 674940374795 4557833082753 :=
  .step 949071 (.zero _ _) row32_697 (by decide +kernel)

private theorem row32_699 : Good 32 2 8 639639822891 4944949776534 :=
  .step 953675 (.zero _ _) row32_698 (by decide +kernel)

private theorem row32_700 : Good 32 2 9 606321037079 5281663892420 :=
  .step 957767 (.zero _ _) row32_699 (by decide +kernel)

private theorem row32_701 : Good 32 2 10 574847936480 5572142495030 :=
  .step 961302 (.zero _ _) row32_700 (by decide +kernel)

private theorem row32_702 : Good 32 2 11 545101668555 5820263360822 :=
  .step 964476 (.zero _ _) row32_701 (by decide +kernel)

private theorem row32_703 : Good 32 2 10 574103175437 5564895068289 :=
  .step 961225 (.zero _ _) row32_634 (by decide +kernel)

private theorem row32_704 : Good 32 3 1 942871033357 896326630011 :=
  .step 868645 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_705 : Good 32 3 2 891074657250 1700080396150 :=
  .step 905443 (.zero _ _) row32_704 (by decide +kernel)

private theorem row32_706 : Good 32 3 3 842929245366 2419198972636 :=
  .step 921473 (.zero _ _) row32_705 (by decide +kernel)

private theorem row32_707 : Good 32 3 4 797855015815 3060641443178 :=
  .step 931627 (.zero _ _) row32_706 (by decide +kernel)

private theorem row32_708 : Good 32 3 5 755523809764 3630790362323 :=
  .step 939364 (.zero _ _) row32_707 (by decide +kernel)

private theorem row32_709 : Good 32 3 6 715685880971 4135455143371 :=
  .step 945523 (.zero _ _) row32_708 (by decide +kernel)

private theorem row32_710 : Good 32 3 7 678141295911 4579977970579 :=
  .step 950647 (.zero _ _) row32_709 (by decide +kernel)

private theorem row32_711 : Good 32 3 8 642721270022 4969284305123 :=
  .step 955037 (.zero _ _) row32_710 (by decide +kernel)

private theorem row32_712 : Good 32 3 9 609278777211 5307923201944 :=
  .step 958879 (.zero _ _) row32_711 (by decide +kernel)

private theorem row32_713 : Good 32 3 10 607454661208 5898360327017 :=
  .step 962297 row32_703 row32_712 (by decide +kernel)

private theorem row32_714 : Good 32 3 11 604230975526 6469466568716 :=
  .step 965376 row32_702 row32_713 (by decide +kernel)

private theorem row32_715 : Good 32 3 12 599770944387 7019203334932 :=
  .step 968240 row32_691 row32_714 (by decide +kernel)

private theorem row32_716 : Good 32 3 13 594194446500 7545572144347 :=
  .step 970807 row32_690 row32_715 (by decide +kernel)

private theorem row32_717 : Good 32 3 14 587633463845 8047184161386 :=
  .step 973180 row32_689 row32_716 (by decide +kernel)

private theorem row32_718 : Good 32 3 15 580209038941 8522981613062 :=
  .step 975435 row32_688 row32_717 (by decide +kernel)

private theorem row32_719 : Good 32 3 16 574219298999 9007075757423 :=
  .step 977540 row32_685 row32_718 (by decide +kernel)

private theorem row32_720 : Good 32 3 17 569423876453 9499611508945 :=
  .step 979470 row32_680 row32_719 (by decide +kernel)

private theorem row32_721 : Good 32 3 18 565613019250 10000356238995 :=
  .step 981330 row32_676 row32_720 (by decide +kernel)

private theorem row32_722 : Good 32 3 19 561652713249 10490738657064 :=
  .step 983087 row32_674 row32_721 (by decide +kernel)

private theorem row32_723 : Good 32 3 20 558423358183 10987872453437 :=
  .step 984751 row32_672 row32_722 (by decide +kernel)

private theorem row32_724 : Good 32 3 21 554915724089 11472803951301 :=
  .step 986333 row32_670 row32_723 (by decide +kernel)

private theorem row32_725 : Good 32 3 22 551934454078 11962363998183 :=
  .step 987840 row32_667 row32_724 (by decide +kernel)

private theorem row32_726 : Good 32 3 23 548587764228 12437670892558 :=
  .step 989280 row32_665 row32_725 (by decide +kernel)

private theorem row32_727 : Good 32 1 19 358733400051 6673385451617 :=
  .step 982696 (.zero _ _) row32_675 (by decide +kernel)

private theorem row32_728 : Good 32 1 18 377746940995 6651355508228 :=
  .step 980875 (.zero _ _) row32_677 (by decide +kernel)

private theorem row32_729 : Good 32 2 18 474965942985 8378706937317 :=
  .step 981082 row32_728 row32_680 (by decide +kernel)

private theorem row32_730 : Good 32 2 19 469058078798 8742272958435 :=
  .step 982853 row32_727 row32_729 (by decide +kernel)

private theorem row32_731 : Good 32 1 17 397430810799 6602988559371 :=
  .step 978899 (.zero _ _) row32_682 (by decide +kernel)

private theorem row32_732 : Good 32 2 17 459627152208 7646114652781 :=
  .step 979164 row32_731 row32_685 (by decide +kernel)

private theorem row32_733 : Good 32 2 15 442434705494 6472921610833 :=
  .step 974987 (.zero _ _) row32_689 (by decide +kernel)

private theorem row32_734 : Good 32 2 16 419821470424 6558349074312 :=
  .step 977121 (.zero _ _) row32_733 (by decide +kernel)

private theorem row32_735 : Good 32 2 14 466111902557 6357708187803 :=
  .step 972644 (.zero _ _) row32_690 (by decide +kernel)

private theorem row32_736 : Good 32 2 15 442237847068 6470015389301 :=
  .step 974936 (.zero _ _) row32_735 (by decide +kernel)

private theorem row32_737 : Good 32 2 11 545548205459 5825058940639 :=
  .step 964547 (.zero _ _) row32_633 (by decide +kernel)

private theorem row32_738 : Good 32 2 12 517399594262 6034601279952 :=
  .step 967421 (.zero _ _) row32_737 (by decide +kernel)

private theorem row32_739 : Good 32 2 13 490773606914 6208685345625 :=
  .step 970112 (.zero _ _) row32_738 (by decide +kernel)

private theorem row32_740 : Good 32 2 12 516974332528 6029614897109 :=
  .step 967357 (.zero _ _) row32_702 (by decide +kernel)

private theorem row32_741 : Good 32 2 11 544393401454 5812673976960 :=
  .step 964406 (.zero _ _) row32_703 (by decide +kernel)

private theorem row32_742 : Good 32 3 1 942632666118 896023384800 :=
  .step 864817 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_743 : Good 32 3 2 890794791392 1699456199789 :=
  .step 904434 (.zero _ _) row32_742 (by decide +kernel)

private theorem row32_744 : Good 32 3 3 842635776651 2418261384622 :=
  .step 920892 (.zero _ _) row32_743 (by decide +kernel)

private theorem row32_745 : Good 32 3 4 797558325116 3059406634477 :=
  .step 931214 (.zero _ _) row32_744 (by decide +kernel)

private theorem row32_746 : Good 32 3 5 755229248434 3629278456114 :=
  .step 939045 (.zero _ _) row32_745 (by decide +kernel)

private theorem row32_747 : Good 32 3 6 715396475863 4133687864887 :=
  .step 945263 (.zero _ _) row32_746 (by decide +kernel)

private theorem row32_748 : Good 32 3 7 677858841582 4577977321169 :=
  .step 950427 (.zero _ _) row32_747 (by decide +kernel)

private theorem row32_749 : Good 32 3 8 642446856361 4967072000462 :=
  .step 954846 (.zero _ _) row32_748 (by decide +kernel)

private theorem row32_750 : Good 32 3 9 609013056007 5305520317463 :=
  .step 958710 (.zero _ _) row32_749 (by decide +kernel)

private theorem row32_751 : Good 32 3 10 577426509947 5597527934703 :=
  .step 962146 (.zero _ _) row32_750 (by decide +kernel)

private theorem row32_752 : Good 32 3 11 575718563423 6155742066557 :=
  .step 965307 row32_741 row32_751 (by decide +kernel)

private theorem row32_753 : Good 32 3 12 572689605343 6694511052604 :=
  .step 968116 row32_740 row32_752 (by decide +kernel)

private theorem row32_754 : Good 32 3 13 568476501660 7211817456927 :=
  .step 970692 row32_739 row32_753 (by decide +kernel)

private theorem row32_755 : Good 32 3 14 563224178314 7706261785310 :=
  .step 973126 row32_735 row32_754 (by decide +kernel)

private theorem row32_756 : Good 32 3 15 557029720653 8176274146134 :=
  .step 975336 row32_736 row32_755 (by decide +kernel)

private theorem row32_757 : Good 32 3 16 550019103209 8621105728829 :=
  .step 977447 row32_734 row32_756 (by decide +kernel)

private theorem row32_758 : Good 32 3 17 545409407778 9092746695386 :=
  .step 979426 row32_732 row32_757 (by decide +kernel)

private theorem row32_759 : Good 32 3 18 541823493294 9573638364401 :=
  .step 981289 row32_729 row32_758 (by decide +kernel)

private theorem row32_760 : Good 32 3 19 538125671365 10045322123294 :=
  .step 983048 row32_730 row32_759 (by decide +kernel)

private theorem row32_761 : Good 32 1 17 397763071627 6608529590201 :=
  .step 978943 (.zero _ _) row32_678 (by decide +kernel)

private theorem row32_762 : Good 32 1 18 377506065307 6647093427325 :=
  .step 980833 (.zero _ _) row32_761 (by decide +kernel)

private theorem row32_763 : Good 32 2 18 455445787086 8030990023416 :=
  .step 981041 row32_762 row32_732 (by decide +kernel)

private theorem row32_764 : Good 32 1 16 418244234275 6533595243961 :=
  .step 976885 (.zero _ _) row32_602 (by decide +kernel)

private theorem row32_765 : Good 32 1 17 396903311159 6594204442618 :=
  .step 978854 (.zero _ _) row32_764 (by decide +kernel)

private theorem row32_766 : Good 32 1 16 418242084380 6533561612577 :=
  .step 976838 (.zero _ _) row32_683 (by decide +kernel)

private theorem row32_767 : Good 32 2 16 441364785072 6898280428948 :=
  .step 977168 row32_766 row32_688 (by decide +kernel)

private theorem row32_768 : Good 32 2 17 439096722078 7301315317558 :=
  .step 979120 row32_765 row32_767 (by decide +kernel)

private theorem row32_769 : Good 32 3 17 544362186941 9075019499435 :=
  .step 979383 row32_768 row32_757 (by decide +kernel)

private theorem row32_770 : Good 32 3 18 539835726470 9538008296791 :=
  .step 981247 row32_763 row32_769 (by decide +kernel)

private theorem row32_771 : Good 32 2 17 398404657431 6619257680295 :=
  .step 979075 (.zero _ _) row32_734 (by decide +kernel)

private theorem row32_772 : Good 32 2 16 419633641907 6555389888103 :=
  .step 977074 (.zero _ _) row32_736 (by decide +kernel)

private theorem row32_773 : Good 32 2 13 491080660761 6212596150368 :=
  .step 970170 (.zero _ _) row32_691 (by decide +kernel)

private theorem row32_774 : Good 32 2 14 465870134268 6354384097236 :=
  .step 972589 (.zero _ _) row32_773 (by decide +kernel)

private theorem row32_775 : Good 32 2 15 442007300917 6466617252689 :=
  .step 974886 (.zero _ _) row32_774 (by decide +kernel)

private theorem row32_776 : Good 32 2 14 465577516475 6350367750901 :=
  .step 972535 (.zero _ _) row32_739 (by decide +kernel)

private theorem row32_777 : Good 32 2 13 490368694820 6203537683335 :=
  .step 970053 (.zero _ _) row32_740 (by decide +kernel)

private theorem row32_778 : Good 32 2 10 574100756844 5564871569193 :=
  .step 961147 (.zero _ _) row32_634 (by decide +kernel)

private theorem row32_779 : Good 32 2 11 544389063046 5812627569490 :=
  .step 964336 (.zero _ _) row32_778 (by decide +kernel)

private theorem row32_780 : Good 32 2 12 516296734906 6021686162645 :=
  .step 967293 (.zero _ _) row32_779 (by decide +kernel)

private theorem row32_781 : Good 32 3 1 942499168969 895858050602 :=
  .step 862687 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_782 : Good 32 3 2 890640621989 1699117566300 :=
  .step 903917 (.zero _ _) row32_781 (by decide +kernel)

private theorem row32_783 : Good 32 3 3 842475346920 2417754300311 :=
  .step 920597 (.zero _ _) row32_782 (by decide +kernel)

private theorem row32_784 : Good 32 3 4 797396901606 3058740314757 :=
  .step 931005 (.zero _ _) row32_783 (by decide +kernel)

private theorem row32_785 : Good 32 3 5 755069520301 3628464088737 :=
  .step 938884 (.zero _ _) row32_784 (by decide +kernel)

private theorem row32_786 : Good 32 3 6 715239943528 4132737368201 :=
  .step 945132 (.zero _ _) row32_785 (by decide +kernel)

private theorem row32_787 : Good 32 3 7 677706369147 4576902602155 :=
  .step 950316 (.zero _ _) row32_786 (by decide +kernel)

private theorem row32_788 : Good 32 3 8 642298975348 4965884904330 :=
  .step 954750 (.zero _ _) row32_787 (by decide +kernel)

private theorem row32_789 : Good 32 3 9 608870094385 5304232483308 :=
  .step 958626 (.zero _ _) row32_788 (by decide +kernel)

private theorem row32_790 : Good 32 3 10 577288597808 5596150048141 :=
  .step 962070 (.zero _ _) row32_789 (by decide +kernel)

private theorem row32_791 : Good 32 3 11 547436403589 5845527697989 :=
  .step 965170 (.zero _ _) row32_790 (by decide +kernel)

private theorem row32_792 : Good 32 3 12 545830687225 6373414489429 :=
  .step 968053 row32_780 row32_791 (by decide +kernel)

private theorem row32_793 : Good 32 3 13 542978007100 6881793915743 :=
  .step 970635 row32_777 row32_792 (by decide +kernel)

private theorem row32_794 : Good 32 3 14 539006180685 7368851050694 :=
  .step 973020 row32_776 row32_793 (by decide +kernel)

private theorem row32_795 : Good 32 3 15 534039630542 7833195381246 :=
  .step 975286 row32_775 row32_794 (by decide +kernel)

private theorem row32_796 : Good 32 3 16 528193560513 8273757372599 :=
  .step 977354 row32_772 row32_795 (by decide +kernel)

private theorem row32_797 : Good 32 3 17 521574190699 8689751889983 :=
  .step 979339 row32_771 row32_796 (by decide +kernel)

private theorem row32_798 : Good 32 2 15 441728511098 6462514588164 :=
  .step 974836 (.zero _ _) row32_776 (by decide +kernel)

private theorem row32_799 : Good 32 2 14 465192066218 6345086294178 :=
  .step 972481 (.zero _ _) row32_777 (by decide +kernel)

private theorem row32_800 : Good 32 2 13 489722903017 6195343390501 :=
  .step 969935 (.zero _ _) row32_780 (by decide +kernel)

private theorem row32_801 : Good 32 3 1 942194580441 895491371820 :=
  .step 857864 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_802 : Good 32 3 2 890295117448 1698370637280 :=
  .step 902854 (.zero _ _) row32_801 (by decide +kernel)

private theorem row32_803 : Good 32 3 3 842118875665 2416639986538 :=
  .step 919998 (.zero _ _) row32_802 (by decide +kernel)

private theorem row32_804 : Good 32 3 4 797040210277 3057280421670 :=
  .step 930584 (.zero _ _) row32_803 (by decide +kernel)

private theorem row32_805 : Good 32 3 5 754717933088 3626683838162 :=
  .step 938560 (.zero _ _) row32_804 (by decide +kernel)

private theorem row32_806 : Good 32 3 6 714896365924 4130663148027 :=
  .step 944868 (.zero _ _) row32_805 (by decide +kernel)

private theorem row32_807 : Good 32 3 7 677372478196 4574560877335 :=
  .step 950093 (.zero _ _) row32_806 (by decide +kernel)

private theorem row32_808 : Good 32 3 8 641975747327 4963301623802 :=
  .step 954557 (.zero _ _) row32_807 (by decide +kernel)

private theorem row32_809 : Good 32 3 9 608558071221 5301432714959 :=
  .step 958456 (.zero _ _) row32_808 (by decide +kernel)

private theorem row32_810 : Good 32 3 10 576988029860 5593157684169 :=
  .step 961918 (.zero _ _) row32_809 (by decide +kernel)

private theorem row32_811 : Good 32 3 11 547147361654 5842365520385 :=
  .step 965033 (.zero _ _) row32_810 (by decide +kernel)

private theorem row32_812 : Good 32 3 12 518930263745 6052676249180 :=
  .step 967928 (.zero _ _) row32_811 (by decide +kernel)

private theorem row32_813 : Good 32 3 13 517427816750 6551913870105 :=
  .step 970519 row32_800 row32_812 (by decide +kernel)

private theorem row32_814 : Good 32 3 14 514747184419 7031641780283 :=
  .step 972966 row32_799 row32_813 (by decide +kernel)

private theorem row32_815 : Good 32 3 15 511008293914 7490235478512 :=
  .step 975237 row32_798 row32_814 (by decide +kernel)

private theorem row32_816 : Good 32 2 14 464578106259 6336688708020 :=
  .step 972427 (.zero _ _) row32_800 (by decide +kernel)

private theorem row32_817 : Good 32 3 1 942018374029 895285166008 :=
  .step 855097 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_818 : Good 32 3 2 890098894058 1697953055490 :=
  .step 902307 (.zero _ _) row32_817 (by decide +kernel)

private theorem row32_819 : Good 32 3 3 841918211344 2416019541992 :=
  .step 919694 (.zero _ _) row32_818 (by decide +kernel)

private theorem row32_820 : Good 32 3 4 796840522071 3056469934948 :=
  .step 930371 (.zero _ _) row32_819 (by decide +kernel)

private theorem row32_821 : Good 32 3 5 754521846247 3625697672378 :=
  .step 938396 (.zero _ _) row32_820 (by decide +kernel)

private theorem row32_822 : Good 32 3 6 714705316440 4129516322529 :=
  .step 944735 (.zero _ _) row32_821 (by decide +kernel)

private theorem row32_823 : Good 32 3 7 677187266022 4573268285124 :=
  .step 949981 (.zero _ _) row32_822 (by decide +kernel)

private theorem row32_824 : Good 32 3 8 641796805215 4961877677725 :=
  .step 954460 (.zero _ _) row32_823 (by decide +kernel)

private theorem row32_825 : Good 32 3 9 608385601983 5299891128878 :=
  .step 958370 (.zero _ _) row32_824 (by decide +kernel)

private theorem row32_826 : Good 32 3 10 576822143352 5591511921456 :=
  .step 961842 (.zero _ _) row32_825 (by decide +kernel)

private theorem row32_827 : Good 32 3 11 546988031643 5840627950456 :=
  .step 964964 (.zero _ _) row32_826 (by decide +kernel)

private theorem row32_828 : Good 32 3 12 518777409123 6050858530089 :=
  .step 967865 (.zero _ _) row32_827 (by decide +kernel)

private theorem row32_829 : Good 32 3 13 492089624726 6225513333833 :=
  .step 970461 (.zero _ _) row32_828 (by decide +kernel)

private theorem row32_830 : Good 32 3 14 490677716666 6697772988571 :=
  .step 972913 row32_816 row32_829 (by decide +kernel)

private theorem row32_831 : Good 32 3 1 941597790994 894807632245 :=
  .step 848560 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_832 : Good 32 3 2 889640281091 1696993069717 :=
  .step 901182 (.zero _ _) row32_831 (by decide +kernel)

private theorem row32_833 : Good 32 3 3 841438269566 2414552763382 :=
  .step 918763 (.zero _ _) row32_832 (by decide +kernel)

private theorem row32_834 : Good 32 3 4 796366515341 3054563042347 :=
  .step 929940 (.zero _ _) row32_833 (by decide +kernel)

private theorem row32_835 : Good 32 3 5 754058925200 3623386168139 :=
  .step 938066 (.zero _ _) row32_834 (by decide +kernel)

private theorem row32_836 : Good 32 3 6 714250778861 4126804340672 :=
  .step 944333 (.zero _ _) row32_835 (by decide +kernel)

private theorem row32_837 : Good 32 3 7 676743944860 4570190581048 :=
  .step 949643 (.zero _ _) row32_836 (by decide +kernel)

private theorem row32_838 : Good 32 3 8 641366394942 4958468517731 :=
  .step 954168 (.zero _ _) row32_837 (by decide +kernel)

private theorem row32_839 : Good 32 3 9 607971950064 5296209043077 :=
  .step 958199 (.zero _ _) row32_838 (by decide +kernel)

private theorem row32_840 : Good 32 3 10 576425194184 5587588449857 :=
  .step 961689 (.zero _ _) row32_839 (by decide +kernel)

private theorem row32_841 : Good 32 3 11 546607540298 5836492577864 :=
  .step 964825 (.zero _ _) row32_840 (by decide +kernel)

private theorem row32_842 : Good 32 3 12 518413060268 6046539247206 :=
  .step 967739 (.zero _ _) row32_841 (by decide +kernel)

private theorem row32_843 : Good 32 3 1 941339832254 894523366183 :=
  .step 844597 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_844 : Good 32 3 2 889365005918 1696426101948 :=
  .step 900603 (.zero _ _) row32_843 (by decide +kernel)

private theorem row32_845 : Good 32 3 3 841162178938 2413718490421 :=
  .step 918446 (.zero _ _) row32_844 (by decide +kernel)

private theorem row32_846 : Good 32 3 4 796095214682 3053480989920 :=
  .step 929722 (.zero _ _) row32_845 (by decide +kernel)

private theorem row32_847 : Good 32 3 5 753794949822 3622077208329 :=
  .step 937900 (.zero _ _) row32_846 (by decide +kernel)

private theorem row32_848 : Good 32 3 6 713995349920 4125289266598 :=
  .step 944198 (.zero _ _) row32_847 (by decide +kernel)

private theorem row32_849 : Good 32 3 7 676497701420 4568489745706 :=
  .step 949530 (.zero _ _) row32_848 (by decide +kernel)

private theorem row32_850 : Good 32 3 8 641129581487 4956601185874 :=
  .step 954070 (.zero _ _) row32_849 (by decide +kernel)

private theorem row32_851 : Good 32 3 9 607744626587 5294193623585 :=
  .step 958113 (.zero _ _) row32_850 (by decide +kernel)

private theorem row32_852 : Good 32 3 10 576207272091 5585442251948 :=
  .step 961612 (.zero _ _) row32_851 (by decide +kernel)

private theorem row32_853 : Good 32 3 11 546398869513 5834232076379 :=
  .step 964756 (.zero _ _) row32_852 (by decide +kernel)

private theorem row32_854 : Good 32 3 1 941034961432 894194348470 :=
  .step 839958 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_855 : Good 32 3 2 889044734489 1695773773564 :=
  .step 900012 (.zero _ _) row32_854 (by decide +kernel)

private theorem row32_856 : Good 32 3 3 840843332463 2412762308078 :=
  .step 918125 (.zero _ _) row32_855 (by decide +kernel)

private theorem row32_857 : Good 32 3 4 795783405663 3052244526190 :=
  .step 929503 (.zero _ _) row32_856 (by decide +kernel)

private theorem row32_858 : Good 32 3 5 753492578597 3620584820653 :=
  .step 937733 (.zero _ _) row32_857 (by decide +kernel)

private theorem row32_859 : Good 32 3 6 713703515062 4123564981636 :=
  .step 944062 (.zero _ _) row32_858 (by decide +kernel)

private theorem row32_860 : Good 32 3 7 676216928908 4566556898842 :=
  .step 949416 (.zero _ _) row32_859 (by decide +kernel)

private theorem row32_861 : Good 32 3 8 640860046194 4954482068434 :=
  .step 953972 (.zero _ _) row32_860 (by decide +kernel)

private theorem row32_862 : Good 32 3 9 607486286926 5291909209176 :=
  .step 958027 (.zero _ _) row32_861 (by decide +kernel)

private theorem row32_863 : Good 32 3 10 575959944869 5583012205297 :=
  .step 961535 (.zero _ _) row32_862 (by decide +kernel)

private theorem row32_864 : Good 32 3 1 940185785343 893308172981 :=
  .step 827286 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_865 : Good 32 3 2 888175921942 1694035136240 :=
  .step 898793 (.zero _ _) row32_864 (by decide +kernel)

private theorem row32_866 : Good 32 3 3 839989309918 2410231599516 :=
  .step 917474 (.zero _ _) row32_865 (by decide +kernel)

private theorem row32_867 : Good 32 3 4 794954790255 3048988272116 :=
  .step 929059 (.zero _ _) row32_866 (by decide +kernel)

private theorem row32_868 : Good 32 3 5 752693618250 3616670087464 :=
  .step 937396 (.zero _ _) row32_867 (by decide +kernel)

private theorem row32_869 : Good 32 3 6 712935854882 4119056847166 :=
  .step 943789 (.zero _ _) row32_868 (by decide +kernel)

private theorem row32_870 : Good 32 3 7 675480992321 4561517111673 :=
  .step 949186 (.zero _ _) row32_869 (by decide +kernel)

private theorem row32_871 : Good 32 3 8 640155640476 4948969268814 :=
  .step 953774 (.zero _ _) row32_870 (by decide +kernel)

private theorem row32_872 : Good 32 3 9 606812856736 5285978546800 :=
  .step 957854 (.zero _ _) row32_871 (by decide +kernel)

private theorem row32_873 : Good 32 3 1 938435222834 891564189292 :=
  .step 802266 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_874 : Good 32 3 2 886452700645 1690668463755 :=
  .step 897521 (.zero _ _) row32_873 (by decide +kernel)

private theorem row32_875 : Good 32 3 3 838326489959 2405383116766 :=
  .step 916807 (.zero _ _) row32_874 (by decide +kernel)

private theorem row32_876 : Good 32 3 4 793350102489 3042759000523 :=
  .step 928382 (.zero _ _) row32_875 (by decide +kernel)

private theorem row32_877 : Good 32 3 5 751152415620 3609192741274 :=
  .step 936884 (.zero _ _) row32_876 (by decide +kernel)

private theorem row32_878 : Good 32 3 6 711465066514 4110490459075 :=
  .step 943513 (.zero _ _) row32_877 (by decide +kernel)

private theorem row32_879 : Good 32 3 7 674078852876 4551982785282 :=
  .step 948955 (.zero _ _) row32_878 (by decide +kernel)

private theorem row32_880 : Good 32 3 8 638819856260 4938579777528 :=
  .step 953575 (.zero _ _) row32_879 (by decide +kernel)

private theorem row32_881 : Good 32 4 1 943174075649 896729220224 :=
  .step 873558 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_882 : Good 32 4 2 891439350022 1700914407833 :=
  .step 906893 (.zero _ _) row32_881 (by decide +kernel)

private theorem row32_883 : Good 32 4 3 843316324299 2420457654983 :=
  .step 922325 (.zero _ _) row32_882 (by decide +kernel)

private theorem row32_884 : Good 32 4 4 798249281126 3062304848073 :=
  .step 932236 (.zero _ _) row32_883 (by decide +kernel)

private theorem row32_885 : Good 32 4 5 755917341404 3632832782559 :=
  .step 939837 (.zero _ _) row32_884 (by decide +kernel)

private theorem row32_886 : Good 32 4 6 716074109964 4137848185834 :=
  .step 945910 (.zero _ _) row32_885 (by decide +kernel)

private theorem row32_887 : Good 32 4 7 678521398180 4582692145304 :=
  .step 950974 (.zero _ _) row32_886 (by decide +kernel)

private theorem row32_888 : Good 32 4 8 676448329583 5243568598407 :=
  .step 955321 row32_880 row32_887 (by decide +kernel)

private theorem row32_889 : Good 32 4 9 672825910069 5885779029230 :=
  .step 959130 row32_872 row32_888 (by decide +kernel)

private theorem row32_890 : Good 32 4 10 667804170312 6506463249210 :=
  .step 962596 row32_863 row32_889 (by decide +kernel)

private theorem row32_891 : Good 32 4 11 661529116701 7103252085702 :=
  .step 965647 row32_853 row32_890 (by decide +kernel)

private theorem row32_892 : Good 32 4 12 654152036134 7674371227867 :=
  .step 968426 row32_842 row32_891 (by decide +kernel)

private theorem row32_893 : Good 32 4 13 645819634963 8218547353409 :=
  .step 971035 row32_829 row32_892 (by decide +kernel)

private theorem row32_894 : Good 32 4 14 637861365536 8751666535852 :=
  .step 973391 row32_830 row32_893 (by decide +kernel)

private theorem row32_895 : Good 32 4 15 631368093031 9291191348940 :=
  .step 975583 row32_815 row32_894 (by decide +kernel)

private theorem row32_896 : Good 32 4 16 626097600875 9837543688825 :=
  .step 977678 row32_796 row32_895 (by decide +kernel)

private theorem row32_897 : Good 32 4 17 620768145521 10372501822890 :=
  .step 979600 row32_797 row32_896 (by decide +kernel)

private theorem row32_898 : Good 32 4 18 616648945709 10918743260009 :=
  .step 981453 row32_770 row32_897 (by decide +kernel)

private theorem row32_899 : Good 32 4 19 612659115675 11459302609978 :=
  .step 983203 row32_760 row32_898 (by decide +kernel)

private theorem row32_900 : Good 32 4 20 609907760283 12016747762979 :=
  .step 984862 row32_723 row32_899 (by decide +kernel)

private theorem row32_901 : Good 32 4 21 607122270501 12568026187953 :=
  .step 986438 row32_724 row32_900 (by decide +kernel)

private theorem row32_902 : Good 32 4 22 604330810409 13113654021330 :=
  .step 987907 row32_725 row32_901 (by decide +kernel)

private theorem row32_903 : Good 32 4 23 601515151951 13653192729988 :=
  .step 989343 row32_726 row32_902 (by decide +kernel)

private theorem row32_904 : Good 32 4 24 599795653616 14213446048102 :=
  .step 990718 row32_658 row32_903 (by decide +kernel)

private theorem row32_905 : Good 32 4 25 597938816071 14766866247345 :=
  .step 992036 row32_659 row32_904 (by decide +kernel)

private theorem row32_906 : Good 32 4 26 595967673766 15313644580114 :=
  .step 993302 row32_660 row32_905 (by decide +kernel)

private theorem row32_907 : Good 32 4 27 593868178239 15853062567077 :=
  .step 994519 row32_661 row32_906 (by decide +kernel)

private theorem row32_908 : Good 32 4 28 592584886985 16411183918143 :=
  .step 995693 row32_560 row32_907 (by decide +kernel)

private theorem row32_909 : Good 32 4 29 591082249487 16960428031312 :=
  .step 996825 row32_561 row32_908 (by decide +kernel)

private theorem row32_910 : Good 32 4 30 589354654700 17499972252864 :=
  .step 997918 row32_562 row32_909 (by decide +kernel)

private theorem row32_911 : Good 32 4 31 587397977007 18029016326125 :=
  .step 998976 row32_563 row32_910 (by decide +kernel)

private theorem row32_912 : Good 32 1 26 250303303605 6403945610882 :=
  .step 993217 (.zero _ _) row32_567 (by decide +kernel)

private theorem row32_913 : Good 32 1 27 237721658268 6319582704052 :=
  .step 994438 (.zero _ _) row32_912 (by decide +kernel)

private theorem row32_914 : Good 32 2 26 466863239064 11974901070809 :=
  .step 993217 row32_912 row32_585 (by decide +kernel)

private theorem row32_915 : Good 32 2 27 455345300388 12133866644582 :=
  .step 994438 row32_913 row32_914 (by decide +kernel)

private theorem row32_916 : Good 32 3 25 562939747354 13893694155823 :=
  .step 991977 row32_585 row32_658 (by decide +kernel)

private theorem row32_917 : Good 32 3 26 558104895486 14331651677783 :=
  .step 993245 row32_914 row32_916 (by decide +kernel)

private theorem row32_918 : Good 32 3 27 552939756137 14751163566242 :=
  .step 994465 row32_915 row32_917 (by decide +kernel)

private theorem row32_919 : Good 32 1 24 277403477711 6543171855824 :=
  .step 990565 (.zero _ _) row32_575 (by decide +kernel)

private theorem row32_920 : Good 32 1 25 263425597972 6476500116898 :=
  .step 991889 (.zero _ _) row32_919 (by decide +kernel)

private theorem row32_921 : Good 32 2 24 475174484409 11236232936779 :=
  .step 990595 row32_919 row32_665 (by decide +kernel)

private theorem row32_922 : Good 32 2 25 464505121787 11447344001226 :=
  .step 991918 row32_920 row32_921 (by decide +kernel)

private theorem row32_923 : Good 32 1 23 291972259225 6595367333747 :=
  .step 989119 (.zero _ _) row32_666 (by decide +kernel)

private theorem row32_924 : Good 32 2 23 485672865045 11000079568379 :=
  .step 989183 row32_923 row32_667 (by decide +kernel)

private theorem row32_925 : Good 32 1 22 307410652604 6637442578442 :=
  .step 987639 (.zero _ _) row32_668 (by decide +kernel)

private theorem row32_926 : Good 32 1 21 323676264381 6665946968527 :=
  .step 986087 (.zero _ _) row32_671 (by decide +kernel)

private theorem row32_927 : Good 32 2 21 489169159089 10099939348608 :=
  .step 986193 row32_926 row32_672 (by decide +kernel)

private theorem row32_928 : Good 32 2 22 479973838861 10388669647279 :=
  .step 987706 row32_925 row32_927 (by decide +kernel)

private theorem row32_929 : Good 32 1 20 340820712245 6679475022502 :=
  .step 984455 (.zero _ _) row32_673 (by decide +kernel)

private theorem row32_930 : Good 32 1 19 358896298924 6676437524727 :=
  .step 982735 (.zero _ _) row32_596 (by decide +kernel)

private theorem row32_931 : Good 32 2 19 487663380274 9092704711390 :=
  .step 982892 row32_930 row32_676 (by decide +kernel)

private theorem row32_932 : Good 32 2 20 480211992387 9432547858756 :=
  .step 984566 row32_929 row32_931 (by decide +kernel)

private theorem row32_933 : Good 32 3 20 557520672956 10969871549811 :=
  .step 984714 row32_932 row32_722 (by decide +kernel)

private theorem row32_934 : Good 32 3 21 554058024311 11454845464845 :=
  .step 986298 row32_927 row32_933 (by decide +kernel)

private theorem row32_935 : Good 32 3 22 550310405052 11926735845439 :=
  .step 987807 row32_928 row32_934 (by decide +kernel)

private theorem row32_936 : Good 32 3 23 547045175692 12402290789610 :=
  .step 989248 row32_924 row32_935 (by decide +kernel)

private theorem row32_937 : Good 32 3 24 543419352080 12862784527683 :=
  .step 990626 row32_921 row32_936 (by decide +kernel)

private theorem row32_938 : Good 32 3 25 539443225583 13307399842806 :=
  .step 991948 row32_922 row32_937 (by decide +kernel)

private theorem row32_939 : Good 32 3 24 545618935085 12915441243784 :=
  .step 990657 row32_584 row32_726 (by decide +kernel)

private theorem row32_940 : Good 32 1 21 323550823843 6663340855216 :=
  .step 986051 (.zero _ _) row32_929 (by decide +kernel)

private theorem row32_941 : Good 32 2 21 472274549843 9747575340698 :=
  .step 986157 row32_940 row32_932 (by decide +kernel)

private theorem row32_942 : Good 32 1 20 340681857421 6676731924701 :=
  .step 984418 (.zero _ _) row32_930 (by decide +kernel)

private theorem row32_943 : Good 32 2 20 462543520331 9082169941600 :=
  .step 984529 row32_942 row32_730 (by decide +kernel)

private theorem row32_944 : Good 32 3 19 536238784222 10009623055578 :=
  .step 983009 row32_730 row32_770 (by decide +kernel)

private theorem row32_945 : Good 32 3 20 532499590140 10471292230590 :=
  .step 984677 row32_943 row32_944 (by decide +kernel)

private theorem row32_946 : Good 32 3 21 529448521218 10939944325412 :=
  .step 986263 row32_941 row32_945 (by decide +kernel)

private theorem row32_947 : Good 32 1 19 358543177372 6669825924494 :=
  .step 982656 (.zero _ _) row32_728 (by decide +kernel)

private theorem row32_948 : Good 32 2 19 450520233891 8393612913895 :=
  .step 982813 row32_947 row32_763 (by decide +kernel)

private theorem row32_949 : Good 32 1 18 377189903041 6641506686351 :=
  .step 980791 (.zero _ _) row32_731 (by decide +kernel)

private theorem row32_950 : Good 32 2 18 435944483214 7684093025414 :=
  .step 981000 row32_949 row32_768 (by decide +kernel)

private theorem row32_951 : Good 32 3 18 517214872754 9133079747649 :=
  .step 981206 row32_950 row32_797 (by decide +kernel)

private theorem row32_952 : Good 32 3 19 513825302650 9586098918195 :=
  .step 982970 row32_948 row32_951 (by decide +kernel)

private theorem row32_953 : Good 32 1 18 376688466631 6632658298997 :=
  .step 980750 (.zero _ _) row32_765 (by decide +kernel)

private theorem row32_954 : Good 32 2 18 397298843833 6997929443427 :=
  .step 980958 row32_953 row32_771 (by decide +kernel)

private theorem row32_955 : Good 32 2 17 398225497806 6616257209912 :=
  .step 979031 (.zero _ _) row32_772 (by decide +kernel)

private theorem row32_956 : Good 32 2 16 419413848456 6551932273944 :=
  .step 977027 (.zero _ _) row32_775 (by decide +kernel)

private theorem row32_957 : Good 32 3 16 506327669549 7926464815856 :=
  .step 977308 row32_956 row32_815 (by decide +kernel)

private theorem row32_958 : Good 32 3 17 500814110636 8339409408654 :=
  .step 979295 row32_955 row32_957 (by decide +kernel)

private theorem row32_959 : Good 32 3 18 495544048761 8745826744383 :=
  .step 981165 row32_954 row32_958 (by decide +kernel)

private theorem row32_960 : Good 32 2 15 440777955681 6448562827598 :=
  .step 974735 (.zero _ _) row32_816 (by decide +kernel)

private theorem row32_961 : Good 32 3 15 488122371753 7150113343340 :=
  .step 975137 row32_960 row32_830 (by decide +kernel)

private theorem row32_962 : Good 32 3 1 941821289196 895059010936 :=
  .step 852022 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_963 : Good 32 3 2 889882376469 1697497224894 :=
  .step 901750 (.zero _ _) row32_962 (by decide +kernel)

private theorem row32_964 : Good 32 3 3 841682778600 2415297189624 :=
  .step 919076 (.zero _ _) row32_963 (by decide +kernel)

private theorem row32_965 : Good 32 3 4 796607836100 3055531054103 :=
  .step 930156 (.zero _ _) row32_964 (by decide +kernel)

private theorem row32_966 : Good 32 3 5 754294515571 3624559798169 :=
  .step 938232 (.zero _ _) row32_965 (by decide +kernel)

private theorem row32_967 : Good 32 3 6 714484673439 4128197134686 :=
  .step 944602 (.zero _ _) row32_966 (by decide +kernel)

private theorem row32_968 : Good 32 3 7 676974015304 4571785130412 :=
  .step 949869 (.zero _ _) row32_967 (by decide +kernel)

private theorem row32_969 : Good 32 3 8 641591291229 4960247227699 :=
  .step 954363 (.zero _ _) row32_968 (by decide +kernel)

private theorem row32_970 : Good 32 3 9 608187978433 5298129468137 :=
  .step 958285 (.zero _ _) row32_969 (by decide +kernel)

private theorem row32_971 : Good 32 3 10 576632377530 5589633830669 :=
  .step 961765 (.zero _ _) row32_970 (by decide +kernel)

private theorem row32_972 : Good 32 3 11 546806058365 5838647838561 :=
  .step 964895 (.zero _ _) row32_971 (by decide +kernel)

private theorem row32_973 : Good 32 3 12 518603079921 6048789654323 :=
  .step 967802 (.zero _ _) row32_972 (by decide +kernel)

private theorem row32_974 : Good 32 3 13 491922751117 6223368105710 :=
  .step 970403 (.zero _ _) row32_973 (by decide +kernel)

private theorem row32_975 : Good 32 3 14 466675643398 6365484896588 :=
  .step 972859 (.zero _ _) row32_974 (by decide +kernel)

private theorem row32_976 : Good 32 3 12 518213385041 6044179265322 :=
  .step 967675 (.zero _ _) row32_853 (by decide +kernel)

private theorem row32_977 : Good 32 3 13 491550081384 6218591036559 :=
  .step 970287 (.zero _ _) row32_976 (by decide +kernel)

private theorem row32_978 : Good 32 3 11 546162286855 5831674714490 :=
  .step 964686 (.zero _ _) row32_863 (by decide +kernel)

private theorem row32_979 : Good 32 3 12 517987266583 6041512020395 :=
  .step 967612 (.zero _ _) row32_978 (by decide +kernel)

private theorem row32_980 : Good 32 3 1 940662820035 893801217579 :=
  .step 834360 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_981 : Good 32 3 2 888660236772 1694999420724 :=
  .step 899409 (.zero _ _) row32_980 (by decide +kernel)

private theorem row32_982 : Good 32 3 3 840463594961 2411632207462 :=
  .step 917801 (.zero _ _) row32_981 (by decide +kernel)

private theorem row32_983 : Good 32 3 4 795413880812 3050787676470 :=
  .step 929282 (.zero _ _) row32_982 (by decide +kernel)

private theorem row32_984 : Good 32 3 5 753135519773 3618830747904 :=
  .step 937565 (.zero _ _) row32_983 (by decide +kernel)

private theorem row32_985 : Good 32 3 6 713359883719 4121542593843 :=
  .step 943926 (.zero _ _) row32_984 (by decide +kernel)

private theorem row32_986 : Good 32 3 7 675887045898 4564293601548 :=
  .step 949301 (.zero _ _) row32_985 (by decide +kernel)

private theorem row32_987 : Good 32 3 8 640543935533 4952004089912 :=
  .step 953873 (.zero _ _) row32_986 (by decide +kernel)

private theorem row32_988 : Good 32 3 9 607183766481 5289241141917 :=
  .step 957940 (.zero _ _) row32_987 (by decide +kernel)

private theorem row32_989 : Good 32 3 10 575670700458 5580177042077 :=
  .step 961457 (.zero _ _) row32_988 (by decide +kernel)

private theorem row32_990 : Good 32 3 11 545885986528 5828694458489 :=
  .step 964617 (.zero _ _) row32_989 (by decide +kernel)

private theorem row32_991 : Good 32 3 10 575316649553 5576714902703 :=
  .step 961380 (.zero _ _) row32_872 (by decide +kernel)

private theorem row32_992 : Good 32 3 9 605538018062 5274813363236 :=
  .step 957592 (.zero _ _) row32_880 (by decide +kernel)

private theorem row32_993 : Good 32 4 1 942978419612 896466951020 :=
  .step 870380 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_994 : Good 32 4 2 891202678622 1700370350226 :=
  .step 905934 (.zero _ _) row32_993 (by decide +kernel)

private theorem row32_995 : Good 32 4 3 843064532571 2419635890730 :=
  .step 921760 (.zero _ _) row32_994 (by decide +kernel)

private theorem row32_996 : Good 32 4 4 797992410529 3061218049697 :=
  .step 931831 (.zero _ _) row32_995 (by decide +kernel)

private theorem row32_997 : Good 32 4 5 755660657214 3631497534979 :=
  .step 939522 (.zero _ _) row32_996 (by decide +kernel)

private theorem row32_998 : Good 32 4 6 715820701377 4136283147993 :=
  .step 945653 (.zero _ _) row32_997 (by decide +kernel)

private theorem row32_999 : Good 32 4 7 678273123006 4580916330528 :=
  .step 950756 (.zero _ _) row32_998 (by decide +kernel)

private theorem row32_1000 : Good 32 4 8 642849551280 4970323001291 :=
  .step 955132 (.zero _ _) row32_999 (by decide +kernel)

private theorem row32_1001 : Good 32 4 9 640908294429 5594892864123 :=
  .step 958963 row32_992 row32_1000 (by decide +kernel)

private theorem row32_1002 : Good 32 4 10 637507383497 6200565222938 :=
  .step 962447 row32_991 row32_1001 (by decide +kernel)

private theorem row32_1003 : Good 32 4 11 632771137168 6784567801377 :=
  .step 965512 row32_990 row32_1002 (by decide +kernel)

private theorem row32_1004 : Good 32 4 12 626853752853 7344931472436 :=
  .step 968302 row32_979 row32_1003 (by decide +kernel)

private theorem row32_1005 : Good 32 4 13 619895983798 7880081668842 :=
  .step 970864 row32_977 row32_1004 (by decide +kernel)

private theorem row32_1006 : Good 32 4 14 612035480568 8388925099761 :=
  .step 973286 row32_975 row32_1005 (by decide +kernel)

private theorem row32_1007 : Good 32 4 15 605692394684 8905119890946 :=
  .step 975534 row32_961 row32_1006 (by decide +kernel)

private theorem row32_1008 : Good 32 4 16 600616293303 9429110736737 :=
  .step 977632 row32_957 row32_1007 (by decide +kernel)

private theorem row32_1009 : Good 32 4 17 595527352615 9942872984155 :=
  .step 979557 row32_958 row32_1008 (by decide +kernel)

private theorem row32_1010 : Good 32 4 18 590438120482 10446585624080 :=
  .step 981371 row32_959 row32_1009 (by decide +kernel)

private theorem row32_1011 : Good 32 4 19 586545069110 10962924431047 :=
  .step 983125 row32_952 row32_1010 (by decide +kernel)

private theorem row32_1012 : Good 32 4 20 583803170893 11494550767930 :=
  .step 984788 row32_945 row32_1011 (by decide +kernel)

private theorem row32_1013 : Good 32 4 21 581049780907 12020503663682 :=
  .step 986368 row32_946 row32_1012 (by decide +kernel)

private theorem row32_1014 : Good 32 4 22 579494900356 12567335129754 :=
  .step 987874 row32_935 row32_1013 (by decide +kernel)

private theorem row32_1015 : Good 32 4 23 577855769486 13109149941998 :=
  .step 989311 row32_936 row32_1014 (by decide +kernel)

private theorem row32_1016 : Good 32 4 24 576229539944 13648027746208 :=
  .step 990687 row32_939 row32_1015 (by decide +kernel)

private theorem row32_1017 : Good 32 4 25 574376149019 14178015601962 :=
  .step 992006 row32_938 row32_1016 (by decide +kernel)

private theorem row32_1018 : Good 32 4 26 573557353708 14731203642899 :=
  .step 993273 row32_917 row32_1017 (by decide +kernel)

private theorem row32_1019 : Good 32 4 27 572521051273 15276921633178 :=
  .step 994492 row32_918 row32_1018 (by decide +kernel)

private theorem row32_1020 : Good 32 1 23 291879098920 6593241449771 :=
  .step 989087 (.zero _ _) row32_925 (by decide +kernel)

private theorem row32_1021 : Good 32 2 23 470471162050 10652213394590 :=
  .step 989151 row32_1020 row32_928 (by decide +kernel)

private theorem row32_1022 : Good 32 3 22 526945715383 11414582929633 :=
  .step 987773 row32_928 row32_946 (by decide +kernel)

private theorem row32_1023 : Good 32 3 23 524092757018 11876268244354 :=
  .step 989215 row32_1021 row32_1022 (by decide +kernel)

private theorem row32_1024 : Good 32 1 22 307299611985 6635022165046 :=
  .step 987605 (.zero _ _) row32_926 (by decide +kernel)

private theorem row32_1025 : Good 32 2 22 463928060130 10038010837399 :=
  .step 987673 row32_1024 row32_941 (by decide +kernel)

private theorem row32_1026 : Good 32 3 22 526133892685 11396796739710 :=
  .step 987740 row32_1025 row32_946 (by decide +kernel)

private theorem row32_1027 : Good 32 1 21 323418423280 6660593343103 :=
  .step 986016 (.zero _ _) row32_942 (by decide +kernel)

private theorem row32_1028 : Good 32 2 21 455494328224 9398092694105 :=
  .step 986122 row32_1027 row32_943 (by decide +kernel)

private theorem row32_1029 : Good 32 3 20 511223244298 10048070880399 :=
  .step 984640 row32_943 row32_952 (by decide +kernel)

private theorem row32_1030 : Good 32 3 21 508399859015 10500272787184 :=
  .step 986228 row32_1028 row32_1029 (by decide +kernel)

private theorem row32_1031 : Good 32 1 20 340526558730 6673667635308 :=
  .step 984380 (.zero _ _) row32_727 (by decide +kernel)

private theorem row32_1032 : Good 32 2 20 444938313939 8733522909693 :=
  .step 984492 row32_1031 row32_948 (by decide +kernel)

private theorem row32_1033 : Good 32 3 20 510329824328 10030304547934 :=
  .step 984603 row32_1032 row32_952 (by decide +kernel)

private theorem row32_1034 : Good 32 1 19 358313824251 6665539588332 :=
  .step 982617 (.zero _ _) row32_762 (by decide +kernel)

private theorem row32_1035 : Good 32 2 19 431998373361 8045713666597 :=
  .step 982774 row32_1034 row32_950 (by decide +kernel)

private theorem row32_1036 : Good 32 3 19 492314394368 9180288312472 :=
  .step 982931 row32_1035 row32_959 (by decide +kernel)

private theorem row32_1037 : Good 32 2 17 398016004788 6612753663392 :=
  .step 978987 (.zero _ _) row32_956 (by decide +kernel)

private theorem row32_1038 : Good 32 2 18 377746940995 6651355508228 :=
  .step 980875 (.zero _ _) row32_1037 (by decide +kernel)

private theorem row32_1039 : Good 32 3 18 494548394071 8728062575135 :=
  .step 981124 row32_1038 row32_958 (by decide +kernel)

private theorem row32_1040 : Good 32 2 16 419148278434 6547760796520 :=
  .step 976980 (.zero _ _) row32_798 (by decide +kernel)

private theorem row32_1041 : Good 32 3 16 484597523130 7581967355117 :=
  .step 977261 row32_1040 row32_961 (by decide +kernel)

private theorem row32_1042 : Good 32 3 17 480181398552 7991823734360 :=
  .step 979251 row32_1037 row32_1041 (by decide +kernel)

private theorem row32_1043 : Good 32 2 15 441361622500 6457124105743 :=
  .step 974785 (.zero _ _) row32_799 (by decide +kernel)

private theorem row32_1044 : Good 32 2 16 418799114470 6542284491539 :=
  .step 976933 (.zero _ _) row32_1043 (by decide +kernel)

private theorem row32_1045 : Good 32 2 15 440776774148 6448545520827 :=
  .step 974684 (.zero _ _) row32_816 (by decide +kernel)

private theorem row32_1046 : Good 32 3 15 465349309117 6812281807708 :=
  .step 975087 row32_1045 row32_975 (by decide +kernel)

private theorem row32_1047 : Good 32 3 16 462970301725 7239684637617 :=
  .step 977214 row32_1044 row32_1046 (by decide +kernel)

private theorem row32_1048 : Good 32 3 13 491740995168 6221036036308 :=
  .step 970345 (.zero _ _) row32_842 (by decide +kernel)

private theorem row32_1049 : Good 32 3 14 466501886733 6363083570728 :=
  .step 972805 (.zero _ _) row32_1048 (by decide +kernel)

private theorem row32_1050 : Good 32 3 15 442610204741 6475516625388 :=
  .step 975037 (.zero _ _) row32_1049 (by decide +kernel)

private theorem row32_1051 : Good 32 3 14 466318138947 6360548588130 :=
  .step 972698 (.zero _ _) row32_977 (by decide +kernel)

private theorem row32_1052 : Good 32 3 13 491334086006 6215829863963 :=
  .step 970229 (.zero _ _) row32_979 (by decide +kernel)

private theorem row32_1053 : Good 32 3 12 517721713944 6038385837052 :=
  .step 967485 (.zero _ _) row32_990 (by decide +kernel)

private theorem row32_1054 : Good 32 3 1 939522602308 892637936965 :=
  .step 817637 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1055 : Good 32 3 2 887515042416 1692734501607 :=
  .step 898164 (.zero _ _) row32_1054 (by decide +kernel)

private theorem row32_1056 : Good 32 3 3 839347801076 2408351917860 :=
  .step 917142 (.zero _ _) row32_1055 (by decide +kernel)

private theorem row32_1057 : Good 32 3 4 794337404385 3046582682573 :=
  .step 928835 (.zero _ _) row32_1056 (by decide +kernel)

private theorem row32_1058 : Good 32 3 5 752101801305 3613790146725 :=
  .step 937226 (.zero _ _) row32_1057 (by decide +kernel)

private theorem row32_1059 : Good 32 3 6 712369795377 4115751632929 :=
  .step 943651 (.zero _ _) row32_1058 (by decide +kernel)

private theorem row32_1060 : Good 32 3 7 674940374795 4557833082753 :=
  .step 949071 (.zero _ _) row32_1059 (by decide +kernel)

private theorem row32_1061 : Good 32 3 8 639639822891 4944949776534 :=
  .step 953675 (.zero _ _) row32_1060 (by decide +kernel)

private theorem row32_1062 : Good 32 3 9 606321037079 5281663892420 :=
  .step 957767 (.zero _ _) row32_1061 (by decide +kernel)

private theorem row32_1063 : Good 32 3 10 574847936480 5572142495030 :=
  .step 961302 (.zero _ _) row32_1062 (by decide +kernel)

private theorem row32_1064 : Good 32 3 11 545101668555 5820263360822 :=
  .step 964476 (.zero _ _) row32_1063 (by decide +kernel)

private theorem row32_1065 : Good 32 3 10 574103175437 5564895068289 :=
  .step 961225 (.zero _ _) row32_992 (by decide +kernel)

private theorem row32_1066 : Good 32 4 1 942871033357 896326630011 :=
  .step 868645 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1067 : Good 32 4 2 891074657250 1700080396150 :=
  .step 905443 (.zero _ _) row32_1066 (by decide +kernel)

private theorem row32_1068 : Good 32 4 3 842929245366 2419198972636 :=
  .step 921473 (.zero _ _) row32_1067 (by decide +kernel)

private theorem row32_1069 : Good 32 4 4 797855015815 3060641443178 :=
  .step 931627 (.zero _ _) row32_1068 (by decide +kernel)

private theorem row32_1070 : Good 32 4 5 755523809764 3630790362323 :=
  .step 939364 (.zero _ _) row32_1069 (by decide +kernel)

private theorem row32_1071 : Good 32 4 6 715685880971 4135455143371 :=
  .step 945523 (.zero _ _) row32_1070 (by decide +kernel)

private theorem row32_1072 : Good 32 4 7 678141295911 4579977970579 :=
  .step 950647 (.zero _ _) row32_1071 (by decide +kernel)

private theorem row32_1073 : Good 32 4 8 642721270022 4969284305123 :=
  .step 955037 (.zero _ _) row32_1072 (by decide +kernel)

private theorem row32_1074 : Good 32 4 9 609278777211 5307923201944 :=
  .step 958879 (.zero _ _) row32_1073 (by decide +kernel)

private theorem row32_1075 : Good 32 4 10 607454661208 5898360327017 :=
  .step 962297 row32_1065 row32_1074 (by decide +kernel)

private theorem row32_1076 : Good 32 4 11 604230975526 6469466568716 :=
  .step 965376 row32_1064 row32_1075 (by decide +kernel)

private theorem row32_1077 : Good 32 4 12 599770944387 7019203334932 :=
  .step 968240 row32_1053 row32_1076 (by decide +kernel)

private theorem row32_1078 : Good 32 4 13 594194446500 7545572144347 :=
  .step 970807 row32_1052 row32_1077 (by decide +kernel)

private theorem row32_1079 : Good 32 4 14 587633463845 8047184161386 :=
  .step 973180 row32_1051 row32_1078 (by decide +kernel)

private theorem row32_1080 : Good 32 4 15 580209038941 8522981613062 :=
  .step 975435 row32_1050 row32_1079 (by decide +kernel)

private theorem row32_1081 : Good 32 4 16 574219298999 9007075757423 :=
  .step 977540 row32_1047 row32_1080 (by decide +kernel)

private theorem row32_1082 : Good 32 4 17 569423876453 9499611508945 :=
  .step 979470 row32_1042 row32_1081 (by decide +kernel)

private theorem row32_1083 : Good 32 4 18 565612501888 10000346953579 :=
  .step 981330 row32_1039 row32_1082 (by decide +kernel)

private theorem row32_1084 : Good 32 4 19 561887749613 10495187429161 :=
  .step 983087 row32_1036 row32_1083 (by decide +kernel)

private theorem row32_1085 : Good 32 4 20 559271959575 11004771397084 :=
  .step 984751 row32_1033 row32_1084 (by decide +kernel)

private theorem row32_1086 : Good 32 4 21 556694894840 11509982786374 :=
  .step 986333 row32_1030 row32_1085 (by decide +kernel)

private theorem row32_1087 : Good 32 4 22 555148986397 12032707860108 :=
  .step 987840 row32_1026 row32_1086 (by decide +kernel)

private theorem row32_1088 : Good 32 4 23 553580198390 12551842677070 :=
  .step 989280 row32_1023 row32_1087 (by decide +kernel)

private theorem row32_1089 : Good 32 1 19 358012994576 6659924553901 :=
  .step 982577 (.zero _ _) row32_949 (by decide +kernel)

private theorem row32_1090 : Good 32 2 19 395301796295 7357652525111 :=
  .step 982735 row32_1089 row32_954 (by decide +kernel)

private theorem row32_1091 : Good 32 3 19 490449130468 9145131126455 :=
  .step 982892 row32_1090 row32_959 (by decide +kernel)

private theorem row32_1092 : Good 32 3 18 474965942985 8378706937317 :=
  .step 981082 row32_1038 row32_1042 (by decide +kernel)

private theorem row32_1093 : Good 32 2 17 397430810799 6602988559371 :=
  .step 978899 (.zero _ _) row32_1044 (by decide +kernel)

private theorem row32_1094 : Good 32 3 17 459627152208 7646114652781 :=
  .step 979164 row32_1093 row32_1047 (by decide +kernel)

private theorem row32_1095 : Good 32 3 15 442434705494 6472921610833 :=
  .step 974987 (.zero _ _) row32_1051 (by decide +kernel)

private theorem row32_1096 : Good 32 3 16 419821470424 6558349074312 :=
  .step 977121 (.zero _ _) row32_1095 (by decide +kernel)

private theorem row32_1097 : Good 32 3 14 466111902557 6357708187803 :=
  .step 972644 (.zero _ _) row32_1052 (by decide +kernel)

private theorem row32_1098 : Good 32 3 15 442237847068 6470015389301 :=
  .step 974936 (.zero _ _) row32_1097 (by decide +kernel)

private theorem row32_1099 : Good 32 3 11 545548205459 5825058940639 :=
  .step 964547 (.zero _ _) row32_991 (by decide +kernel)

private theorem row32_1100 : Good 32 3 12 517399594262 6034601279952 :=
  .step 967421 (.zero _ _) row32_1099 (by decide +kernel)

private theorem row32_1101 : Good 32 3 13 490773606914 6208685345625 :=
  .step 970112 (.zero _ _) row32_1100 (by decide +kernel)

private theorem row32_1102 : Good 32 3 12 516974332528 6029614897109 :=
  .step 967357 (.zero _ _) row32_1064 (by decide +kernel)

private theorem row32_1103 : Good 32 3 11 544393401454 5812673976960 :=
  .step 964406 (.zero _ _) row32_1065 (by decide +kernel)

private theorem row32_1104 : Good 32 4 1 942632666118 896023384800 :=
  .step 864817 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1105 : Good 32 4 2 890794791392 1699456199789 :=
  .step 904434 (.zero _ _) row32_1104 (by decide +kernel)

private theorem row32_1106 : Good 32 4 3 842635776651 2418261384622 :=
  .step 920892 (.zero _ _) row32_1105 (by decide +kernel)

private theorem row32_1107 : Good 32 4 4 797558325116 3059406634477 :=
  .step 931214 (.zero _ _) row32_1106 (by decide +kernel)

private theorem row32_1108 : Good 32 4 5 755229248434 3629278456114 :=
  .step 939045 (.zero _ _) row32_1107 (by decide +kernel)

private theorem row32_1109 : Good 32 4 6 715396475863 4133687864887 :=
  .step 945263 (.zero _ _) row32_1108 (by decide +kernel)

private theorem row32_1110 : Good 32 4 7 677858841582 4577977321169 :=
  .step 950427 (.zero _ _) row32_1109 (by decide +kernel)

private theorem row32_1111 : Good 32 4 8 642446856361 4967072000462 :=
  .step 954846 (.zero _ _) row32_1110 (by decide +kernel)

private theorem row32_1112 : Good 32 4 9 609013056007 5305520317463 :=
  .step 958710 (.zero _ _) row32_1111 (by decide +kernel)

private theorem row32_1113 : Good 32 4 10 577426509947 5597527934703 :=
  .step 962146 (.zero _ _) row32_1112 (by decide +kernel)

private theorem row32_1114 : Good 32 4 11 575718563423 6155742066557 :=
  .step 965307 row32_1103 row32_1113 (by decide +kernel)

private theorem row32_1115 : Good 32 4 12 572689605343 6694511052604 :=
  .step 968116 row32_1102 row32_1114 (by decide +kernel)

private theorem row32_1116 : Good 32 4 13 568476501660 7211817456927 :=
  .step 970692 row32_1101 row32_1115 (by decide +kernel)

private theorem row32_1117 : Good 32 4 14 563224178314 7706261785310 :=
  .step 973126 row32_1097 row32_1116 (by decide +kernel)

private theorem row32_1118 : Good 32 4 15 557029720653 8176274146134 :=
  .step 975336 row32_1098 row32_1117 (by decide +kernel)

private theorem row32_1119 : Good 32 4 16 550019103209 8621105728829 :=
  .step 977447 row32_1096 row32_1118 (by decide +kernel)

private theorem row32_1120 : Good 32 4 17 545409407778 9092746695386 :=
  .step 979426 row32_1094 row32_1119 (by decide +kernel)

private theorem row32_1121 : Good 32 4 18 541823493294 9573638364401 :=
  .step 981289 row32_1092 row32_1120 (by decide +kernel)

private theorem row32_1122 : Good 32 4 19 539212730382 10065900196507 :=
  .step 983048 row32_1091 row32_1121 (by decide +kernel)

private theorem row32_1123 : Good 32 2 17 397763071627 6608529590201 :=
  .step 978943 (.zero _ _) row32_1040 (by decide +kernel)

private theorem row32_1124 : Good 32 2 18 377506065307 6647093427325 :=
  .step 980833 (.zero _ _) row32_1123 (by decide +kernel)

private theorem row32_1125 : Good 32 3 18 455445787086 8030990023416 :=
  .step 981041 row32_1124 row32_1094 (by decide +kernel)

private theorem row32_1126 : Good 32 2 16 418244234275 6533595243961 :=
  .step 976885 (.zero _ _) row32_960 (by decide +kernel)

private theorem row32_1127 : Good 32 2 17 396903311159 6594204442618 :=
  .step 978854 (.zero _ _) row32_1126 (by decide +kernel)

private theorem row32_1128 : Good 32 2 16 418242084380 6533561612577 :=
  .step 976838 (.zero _ _) row32_1045 (by decide +kernel)

private theorem row32_1129 : Good 32 3 16 441364785072 6898280428948 :=
  .step 977168 row32_1128 row32_1050 (by decide +kernel)

private theorem row32_1130 : Good 32 3 17 439096722078 7301315317558 :=
  .step 979120 row32_1127 row32_1129 (by decide +kernel)

private theorem row32_1131 : Good 32 4 17 544362186941 9075019499435 :=
  .step 979383 row32_1130 row32_1119 (by decide +kernel)

private theorem row32_1132 : Good 32 4 18 539835726470 9538008296791 :=
  .step 981247 row32_1125 row32_1131 (by decide +kernel)

private theorem row32_1133 : Good 32 3 17 398404657431 6619257680295 :=
  .step 979075 (.zero _ _) row32_1096 (by decide +kernel)

private theorem row32_1134 : Good 32 3 16 419633641907 6555389888103 :=
  .step 977074 (.zero _ _) row32_1098 (by decide +kernel)

private theorem row32_1135 : Good 32 3 13 491080660761 6212596150368 :=
  .step 970170 (.zero _ _) row32_1053 (by decide +kernel)

private theorem row32_1136 : Good 32 3 14 465870134268 6354384097236 :=
  .step 972589 (.zero _ _) row32_1135 (by decide +kernel)

private theorem row32_1137 : Good 32 3 15 442007300917 6466617252689 :=
  .step 974886 (.zero _ _) row32_1136 (by decide +kernel)

private theorem row32_1138 : Good 32 3 14 465577516475 6350367750901 :=
  .step 972535 (.zero _ _) row32_1101 (by decide +kernel)

private theorem row32_1139 : Good 32 3 13 490368694820 6203537683335 :=
  .step 970053 (.zero _ _) row32_1102 (by decide +kernel)

private theorem row32_1140 : Good 32 3 10 574100756844 5564871569193 :=
  .step 961147 (.zero _ _) row32_992 (by decide +kernel)

private theorem row32_1141 : Good 32 3 11 544389063046 5812627569490 :=
  .step 964336 (.zero _ _) row32_1140 (by decide +kernel)

private theorem row32_1142 : Good 32 3 12 516296734906 6021686162645 :=
  .step 967293 (.zero _ _) row32_1141 (by decide +kernel)

private theorem row32_1143 : Good 32 4 1 942499168969 895858050602 :=
  .step 862687 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1144 : Good 32 4 2 890640621989 1699117566300 :=
  .step 903917 (.zero _ _) row32_1143 (by decide +kernel)

private theorem row32_1145 : Good 32 4 3 842475346920 2417754300311 :=
  .step 920597 (.zero _ _) row32_1144 (by decide +kernel)

private theorem row32_1146 : Good 32 4 4 797396901606 3058740314757 :=
  .step 931005 (.zero _ _) row32_1145 (by decide +kernel)

private theorem row32_1147 : Good 32 4 5 755069520301 3628464088737 :=
  .step 938884 (.zero _ _) row32_1146 (by decide +kernel)

private theorem row32_1148 : Good 32 4 6 715239943528 4132737368201 :=
  .step 945132 (.zero _ _) row32_1147 (by decide +kernel)

private theorem row32_1149 : Good 32 4 7 677706369147 4576902602155 :=
  .step 950316 (.zero _ _) row32_1148 (by decide +kernel)

private theorem row32_1150 : Good 32 4 8 642298975348 4965884904330 :=
  .step 954750 (.zero _ _) row32_1149 (by decide +kernel)

private theorem row32_1151 : Good 32 4 9 608870094385 5304232483308 :=
  .step 958626 (.zero _ _) row32_1150 (by decide +kernel)

private theorem row32_1152 : Good 32 4 10 577288597808 5596150048141 :=
  .step 962070 (.zero _ _) row32_1151 (by decide +kernel)

private theorem row32_1153 : Good 32 4 11 547436403589 5845527697989 :=
  .step 965170 (.zero _ _) row32_1152 (by decide +kernel)

private theorem row32_1154 : Good 32 4 12 545830687225 6373414489429 :=
  .step 968053 row32_1142 row32_1153 (by decide +kernel)

private theorem row32_1155 : Good 32 4 13 542978007100 6881793915743 :=
  .step 970635 row32_1139 row32_1154 (by decide +kernel)

private theorem row32_1156 : Good 32 4 14 539006180685 7368851050694 :=
  .step 973020 row32_1138 row32_1155 (by decide +kernel)

private theorem row32_1157 : Good 32 4 15 534039630542 7833195381246 :=
  .step 975286 row32_1137 row32_1156 (by decide +kernel)

private theorem row32_1158 : Good 32 4 16 528193560513 8273757372599 :=
  .step 977354 row32_1134 row32_1157 (by decide +kernel)

private theorem row32_1159 : Good 32 4 17 521574190699 8689751889983 :=
  .step 979339 row32_1133 row32_1158 (by decide +kernel)

private theorem row32_1160 : Good 32 3 15 441728511098 6462514588164 :=
  .step 974836 (.zero _ _) row32_1138 (by decide +kernel)

private theorem row32_1161 : Good 32 3 14 465192066218 6345086294178 :=
  .step 972481 (.zero _ _) row32_1139 (by decide +kernel)

private theorem row32_1162 : Good 32 3 13 489722903017 6195343390501 :=
  .step 969935 (.zero _ _) row32_1142 (by decide +kernel)

private theorem row32_1163 : Good 32 4 1 942194580441 895491371820 :=
  .step 857864 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1164 : Good 32 4 2 890295117448 1698370637280 :=
  .step 902854 (.zero _ _) row32_1163 (by decide +kernel)

private theorem row32_1165 : Good 32 4 3 842118875665 2416639986538 :=
  .step 919998 (.zero _ _) row32_1164 (by decide +kernel)

private theorem row32_1166 : Good 32 4 4 797040210277 3057280421670 :=
  .step 930584 (.zero _ _) row32_1165 (by decide +kernel)

private theorem row32_1167 : Good 32 4 5 754717933088 3626683838162 :=
  .step 938560 (.zero _ _) row32_1166 (by decide +kernel)

private theorem row32_1168 : Good 32 4 6 714896365924 4130663148027 :=
  .step 944868 (.zero _ _) row32_1167 (by decide +kernel)

private theorem row32_1169 : Good 32 4 7 677372478196 4574560877335 :=
  .step 950093 (.zero _ _) row32_1168 (by decide +kernel)

private theorem row32_1170 : Good 32 4 8 641975747327 4963301623802 :=
  .step 954557 (.zero _ _) row32_1169 (by decide +kernel)

private theorem row32_1171 : Good 32 4 9 608558071221 5301432714959 :=
  .step 958456 (.zero _ _) row32_1170 (by decide +kernel)

private theorem row32_1172 : Good 32 4 10 576988029860 5593157684169 :=
  .step 961918 (.zero _ _) row32_1171 (by decide +kernel)

private theorem row32_1173 : Good 32 4 11 547147361654 5842365520385 :=
  .step 965033 (.zero _ _) row32_1172 (by decide +kernel)

private theorem row32_1174 : Good 32 4 12 518930263745 6052676249180 :=
  .step 967928 (.zero _ _) row32_1173 (by decide +kernel)

private theorem row32_1175 : Good 32 4 13 517427816750 6551913870105 :=
  .step 970519 row32_1162 row32_1174 (by decide +kernel)

private theorem row32_1176 : Good 32 4 14 514747184419 7031641780283 :=
  .step 972966 row32_1161 row32_1175 (by decide +kernel)

private theorem row32_1177 : Good 32 4 15 511008293914 7490235478512 :=
  .step 975237 row32_1160 row32_1176 (by decide +kernel)

private theorem row32_1178 : Good 32 3 14 464578106259 6336688708020 :=
  .step 972427 (.zero _ _) row32_1162 (by decide +kernel)

private theorem row32_1179 : Good 32 4 1 942018374029 895285166008 :=
  .step 855097 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1180 : Good 32 4 2 890098894058 1697953055490 :=
  .step 902307 (.zero _ _) row32_1179 (by decide +kernel)

private theorem row32_1181 : Good 32 4 3 841918211344 2416019541992 :=
  .step 919694 (.zero _ _) row32_1180 (by decide +kernel)

private theorem row32_1182 : Good 32 4 4 796840522071 3056469934948 :=
  .step 930371 (.zero _ _) row32_1181 (by decide +kernel)

private theorem row32_1183 : Good 32 4 5 754521846247 3625697672378 :=
  .step 938396 (.zero _ _) row32_1182 (by decide +kernel)

private theorem row32_1184 : Good 32 4 6 714705316440 4129516322529 :=
  .step 944735 (.zero _ _) row32_1183 (by decide +kernel)

private theorem row32_1185 : Good 32 4 7 677187266022 4573268285124 :=
  .step 949981 (.zero _ _) row32_1184 (by decide +kernel)

private theorem row32_1186 : Good 32 4 8 641796805215 4961877677725 :=
  .step 954460 (.zero _ _) row32_1185 (by decide +kernel)

private theorem row32_1187 : Good 32 4 9 608385601983 5299891128878 :=
  .step 958370 (.zero _ _) row32_1186 (by decide +kernel)

private theorem row32_1188 : Good 32 4 10 576822143352 5591511921456 :=
  .step 961842 (.zero _ _) row32_1187 (by decide +kernel)

private theorem row32_1189 : Good 32 4 11 546988031643 5840627950456 :=
  .step 964964 (.zero _ _) row32_1188 (by decide +kernel)

private theorem row32_1190 : Good 32 4 12 518777409123 6050858530089 :=
  .step 967865 (.zero _ _) row32_1189 (by decide +kernel)

private theorem row32_1191 : Good 32 4 13 492089624726 6225513333833 :=
  .step 970461 (.zero _ _) row32_1190 (by decide +kernel)

private theorem row32_1192 : Good 32 4 14 490677716666 6697772988571 :=
  .step 972913 row32_1178 row32_1191 (by decide +kernel)

private theorem row32_1193 : Good 32 4 1 941597790994 894807632245 :=
  .step 848560 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1194 : Good 32 4 2 889640281091 1696993069717 :=
  .step 901182 (.zero _ _) row32_1193 (by decide +kernel)

private theorem row32_1195 : Good 32 4 3 841438269566 2414552763382 :=
  .step 918763 (.zero _ _) row32_1194 (by decide +kernel)

private theorem row32_1196 : Good 32 4 4 796366515341 3054563042347 :=
  .step 929940 (.zero _ _) row32_1195 (by decide +kernel)

private theorem row32_1197 : Good 32 4 5 754058925200 3623386168139 :=
  .step 938066 (.zero _ _) row32_1196 (by decide +kernel)

private theorem row32_1198 : Good 32 4 6 714250778861 4126804340672 :=
  .step 944333 (.zero _ _) row32_1197 (by decide +kernel)

private theorem row32_1199 : Good 32 4 7 676743944860 4570190581048 :=
  .step 949643 (.zero _ _) row32_1198 (by decide +kernel)

private theorem row32_1200 : Good 32 4 8 641366394942 4958468517731 :=
  .step 954168 (.zero _ _) row32_1199 (by decide +kernel)

private theorem row32_1201 : Good 32 4 9 607971950064 5296209043077 :=
  .step 958199 (.zero _ _) row32_1200 (by decide +kernel)

private theorem row32_1202 : Good 32 4 10 576425194184 5587588449857 :=
  .step 961689 (.zero _ _) row32_1201 (by decide +kernel)

private theorem row32_1203 : Good 32 4 11 546607540298 5836492577864 :=
  .step 964825 (.zero _ _) row32_1202 (by decide +kernel)

private theorem row32_1204 : Good 32 4 12 518413060268 6046539247206 :=
  .step 967739 (.zero _ _) row32_1203 (by decide +kernel)

private theorem row32_1205 : Good 32 4 1 941339832254 894523366183 :=
  .step 844597 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1206 : Good 32 4 2 889365005918 1696426101948 :=
  .step 900603 (.zero _ _) row32_1205 (by decide +kernel)

private theorem row32_1207 : Good 32 4 3 841162178938 2413718490421 :=
  .step 918446 (.zero _ _) row32_1206 (by decide +kernel)

private theorem row32_1208 : Good 32 4 4 796095214682 3053480989920 :=
  .step 929722 (.zero _ _) row32_1207 (by decide +kernel)

private theorem row32_1209 : Good 32 4 5 753794949822 3622077208329 :=
  .step 937900 (.zero _ _) row32_1208 (by decide +kernel)

private theorem row32_1210 : Good 32 4 6 713995349920 4125289266598 :=
  .step 944198 (.zero _ _) row32_1209 (by decide +kernel)

private theorem row32_1211 : Good 32 4 7 676497701420 4568489745706 :=
  .step 949530 (.zero _ _) row32_1210 (by decide +kernel)

private theorem row32_1212 : Good 32 4 8 641129581487 4956601185874 :=
  .step 954070 (.zero _ _) row32_1211 (by decide +kernel)

private theorem row32_1213 : Good 32 4 9 607744626587 5294193623585 :=
  .step 958113 (.zero _ _) row32_1212 (by decide +kernel)

private theorem row32_1214 : Good 32 4 10 576207272091 5585442251948 :=
  .step 961612 (.zero _ _) row32_1213 (by decide +kernel)

private theorem row32_1215 : Good 32 4 11 546398869513 5834232076379 :=
  .step 964756 (.zero _ _) row32_1214 (by decide +kernel)

private theorem row32_1216 : Good 32 4 1 941034961432 894194348470 :=
  .step 839958 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1217 : Good 32 4 2 889044734489 1695773773564 :=
  .step 900012 (.zero _ _) row32_1216 (by decide +kernel)

private theorem row32_1218 : Good 32 4 3 840843332463 2412762308078 :=
  .step 918125 (.zero _ _) row32_1217 (by decide +kernel)

private theorem row32_1219 : Good 32 4 4 795783405663 3052244526190 :=
  .step 929503 (.zero _ _) row32_1218 (by decide +kernel)

private theorem row32_1220 : Good 32 4 5 753492578597 3620584820653 :=
  .step 937733 (.zero _ _) row32_1219 (by decide +kernel)

private theorem row32_1221 : Good 32 4 6 713703515062 4123564981636 :=
  .step 944062 (.zero _ _) row32_1220 (by decide +kernel)

private theorem row32_1222 : Good 32 4 7 676216928908 4566556898842 :=
  .step 949416 (.zero _ _) row32_1221 (by decide +kernel)

private theorem row32_1223 : Good 32 4 8 640860046194 4954482068434 :=
  .step 953972 (.zero _ _) row32_1222 (by decide +kernel)

private theorem row32_1224 : Good 32 4 9 607486286926 5291909209176 :=
  .step 958027 (.zero _ _) row32_1223 (by decide +kernel)

private theorem row32_1225 : Good 32 4 10 575959944869 5583012205297 :=
  .step 961535 (.zero _ _) row32_1224 (by decide +kernel)

private theorem row32_1226 : Good 32 4 1 940185785343 893308172981 :=
  .step 827286 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1227 : Good 32 4 2 888175921942 1694035136240 :=
  .step 898793 (.zero _ _) row32_1226 (by decide +kernel)

private theorem row32_1228 : Good 32 4 3 839989309918 2410231599516 :=
  .step 917474 (.zero _ _) row32_1227 (by decide +kernel)

private theorem row32_1229 : Good 32 4 4 794954790255 3048988272116 :=
  .step 929059 (.zero _ _) row32_1228 (by decide +kernel)

private theorem row32_1230 : Good 32 4 5 752693618250 3616670087464 :=
  .step 937396 (.zero _ _) row32_1229 (by decide +kernel)

private theorem row32_1231 : Good 32 4 6 712935854882 4119056847166 :=
  .step 943789 (.zero _ _) row32_1230 (by decide +kernel)

private theorem row32_1232 : Good 32 4 7 675480992321 4561517111673 :=
  .step 949186 (.zero _ _) row32_1231 (by decide +kernel)

private theorem row32_1233 : Good 32 4 8 640155640476 4948969268814 :=
  .step 953774 (.zero _ _) row32_1232 (by decide +kernel)

private theorem row32_1234 : Good 32 4 9 606812856736 5285978546800 :=
  .step 957854 (.zero _ _) row32_1233 (by decide +kernel)

private theorem row32_1235 : Good 32 4 1 938435222834 891564189292 :=
  .step 802266 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1236 : Good 32 4 2 886452700645 1690668463755 :=
  .step 897521 (.zero _ _) row32_1235 (by decide +kernel)

private theorem row32_1237 : Good 32 4 3 838326489959 2405383116766 :=
  .step 916807 (.zero _ _) row32_1236 (by decide +kernel)

private theorem row32_1238 : Good 32 4 4 793350102489 3042759000523 :=
  .step 928382 (.zero _ _) row32_1237 (by decide +kernel)

private theorem row32_1239 : Good 32 4 5 751152415620 3609192741274 :=
  .step 936884 (.zero _ _) row32_1238 (by decide +kernel)

private theorem row32_1240 : Good 32 4 6 711465066514 4110490459075 :=
  .step 943513 (.zero _ _) row32_1239 (by decide +kernel)

private theorem row32_1241 : Good 32 4 7 674078852876 4551982785282 :=
  .step 948955 (.zero _ _) row32_1240 (by decide +kernel)

private theorem row32_1242 : Good 32 4 8 638819856260 4938579777528 :=
  .step 953575 (.zero _ _) row32_1241 (by decide +kernel)

private theorem row32_1243 : Good 32 5 1 943174075649 896729220224 :=
  .step 873558 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1244 : Good 32 5 2 891439350022 1700914407833 :=
  .step 906893 (.zero _ _) row32_1243 (by decide +kernel)

private theorem row32_1245 : Good 32 5 3 843316324299 2420457654983 :=
  .step 922325 (.zero _ _) row32_1244 (by decide +kernel)

private theorem row32_1246 : Good 32 5 4 798249281126 3062304848073 :=
  .step 932236 (.zero _ _) row32_1245 (by decide +kernel)

private theorem row32_1247 : Good 32 5 5 755917341404 3632832782559 :=
  .step 939837 (.zero _ _) row32_1246 (by decide +kernel)

private theorem row32_1248 : Good 32 5 6 716074109964 4137848185834 :=
  .step 945910 (.zero _ _) row32_1247 (by decide +kernel)

private theorem row32_1249 : Good 32 5 7 678521398180 4582692145304 :=
  .step 950974 (.zero _ _) row32_1248 (by decide +kernel)

private theorem row32_1250 : Good 32 5 8 676448329583 5243568598407 :=
  .step 955321 row32_1242 row32_1249 (by decide +kernel)

private theorem row32_1251 : Good 32 5 9 672825910069 5885779029230 :=
  .step 959130 row32_1234 row32_1250 (by decide +kernel)

private theorem row32_1252 : Good 32 5 10 667804170312 6506463249210 :=
  .step 962596 row32_1225 row32_1251 (by decide +kernel)

private theorem row32_1253 : Good 32 5 11 661529116701 7103252085702 :=
  .step 965647 row32_1215 row32_1252 (by decide +kernel)

private theorem row32_1254 : Good 32 5 12 654152036134 7674371227867 :=
  .step 968426 row32_1204 row32_1253 (by decide +kernel)

private theorem row32_1255 : Good 32 5 13 645819634963 8218547353409 :=
  .step 971035 row32_1191 row32_1254 (by decide +kernel)

private theorem row32_1256 : Good 32 5 14 637861365536 8751666535852 :=
  .step 973391 row32_1192 row32_1255 (by decide +kernel)

private theorem row32_1257 : Good 32 5 15 631368093031 9291191348940 :=
  .step 975583 row32_1177 row32_1256 (by decide +kernel)

private theorem row32_1258 : Good 32 5 16 626097600875 9837543688825 :=
  .step 977678 row32_1158 row32_1257 (by decide +kernel)

private theorem row32_1259 : Good 32 5 17 620768145521 10372501822890 :=
  .step 979600 row32_1159 row32_1258 (by decide +kernel)

private theorem row32_1260 : Good 32 5 18 616648945709 10918743260009 :=
  .step 981453 row32_1132 row32_1259 (by decide +kernel)

private theorem row32_1261 : Good 32 5 19 612714350008 11460353471143 :=
  .step 983203 row32_1122 row32_1260 (by decide +kernel)

private theorem row32_1262 : Good 32 5 20 610003241767 12018658267956 :=
  .step 984862 row32_1085 row32_1261 (by decide +kernel)

private theorem row32_1263 : Good 32 5 21 607303035229 12571819497492 :=
  .step 986438 row32_1086 row32_1262 (by decide +kernel)

private theorem row32_1264 : Good 32 5 22 604665026418 13120993597545 :=
  .step 987907 row32_1087 row32_1263 (by decide +kernel)

private theorem row32_1265 : Good 32 5 23 602084661010 13666256302796 :=
  .step 989343 row32_1088 row32_1264 (by decide +kernel)

private theorem row32_1266 : Good 32 5 24 600780404150 14237005624934 :=
  .step 990718 row32_1016 row32_1265 (by decide +kernel)

private theorem row32_1267 : Good 32 5 25 599450126780 14804512205520 :=
  .step 992036 row32_1017 row32_1266 (by decide +kernel)

private theorem row32_1268 : Good 32 5 26 598147197456 15370084881206 :=
  .step 993302 row32_1018 row32_1267 (by decide +kernel)

private theorem row32_1269 : Good 32 5 27 596859183522 15933469216082 :=
  .step 994519 row32_1019 row32_1268 (by decide +kernel)

private theorem row32_1270 : Good 32 5 28 596644590656 16524344875692 :=
  .step 995693 row32_908 row32_1269 (by decide +kernel)

private theorem row32_1271 : Good 32 5 29 596365632189 17112935753457 :=
  .step 996825 row32_909 row32_1270 (by decide +kernel)

private theorem row32_1272 : Good 32 5 30 596014388589 17698813400525 :=
  .step 997918 row32_910 row32_1271 (by decide +kernel)

private theorem row32_1273 : Good 32 5 31 595583148499 18281524002539 :=
  .step 998976 row32_911 row32_1272 (by decide +kernel)

private theorem row32_1274 : Good 32 1 26 250236520835 6402215275307 :=
  .step 993160 (.zero _ _) row32_573 (by decide +kernel)

private theorem row32_1275 : Good 32 2 26 453721909257 11634354871599 :=
  .step 993188 row32_1274 row32_922 (by decide +kernel)

private theorem row32_1276 : Good 32 3 26 535129361876 13735416605225 :=
  .step 993217 row32_1275 row32_938 (by decide +kernel)

private theorem row32_1277 : Good 32 3 27 531118968282 14163089239383 :=
  .step 994438 row32_915 row32_1276 (by decide +kernel)

private theorem row32_1278 : Good 32 4 25 574376097566 14178014317395 :=
  .step 991977 row32_938 row32_1016 (by decide +kernel)

private theorem row32_1279 : Good 32 4 26 572401086642 14701175883330 :=
  .step 993245 row32_1276 row32_1278 (by decide +kernel)

private theorem row32_1280 : Good 32 4 27 570326069766 15217731793849 :=
  .step 994465 row32_1277 row32_1279 (by decide +kernel)

private theorem row32_1281 : Good 32 1 24 277324299224 6541282257036 :=
  .step 990534 (.zero _ _) row32_663 (by decide +kernel)

private theorem row32_1282 : Good 32 1 25 263350007791 6474620664171 :=
  .step 991859 (.zero _ _) row32_1281 (by decide +kernel)

private theorem row32_1283 : Good 32 2 24 475161218235 11235915952731 :=
  .step 990565 row32_1281 row32_924 (by decide +kernel)

private theorem row32_1284 : Good 32 2 25 464488418991 11446928231120 :=
  .step 991889 row32_1282 row32_1283 (by decide +kernel)

private theorem row32_1285 : Good 32 1 24 277240298447 6539279561434 :=
  .step 990472 (.zero _ _) row32_923 (by decide +kernel)

private theorem row32_1286 : Good 32 2 24 460721947104 10891084014463 :=
  .step 990534 row32_1285 row32_1021 (by decide +kernel)

private theorem row32_1287 : Good 32 3 24 520895651180 12324104593843 :=
  .step 990595 row32_1286 row32_1023 (by decide +kernel)

private theorem row32_1288 : Good 32 3 25 518053467569 12774479143785 :=
  .step 991918 row32_1284 row32_1287 (by decide +kernel)

private theorem row32_1289 : Good 32 1 23 291878621800 6593230568156 :=
  .step 989055 (.zero _ _) row32_925 (by decide +kernel)

private theorem row32_1290 : Good 32 2 23 455235736094 10304064298580 :=
  .step 989119 row32_1289 row32_1025 (by decide +kernel)

private theorem row32_1291 : Good 32 3 23 522552178624 11840987207977 :=
  .step 989183 row32_1290 row32_1026 (by decide +kernel)

private theorem row32_1292 : Good 32 3 24 519432706438 12289141183543 :=
  .step 990565 row32_1286 row32_1291 (by decide +kernel)

private theorem row32_1293 : Good 32 1 22 307179463755 6632406214820 :=
  .step 987538 (.zero _ _) row32_940 (by decide +kernel)

private theorem row32_1294 : Good 32 2 22 447990467539 9690187288066 :=
  .step 987639 row32_1293 row32_1028 (by decide +kernel)

private theorem row32_1295 : Good 32 1 21 323270412576 6657525387154 :=
  .step 985981 (.zero _ _) row32_1031 (by decide +kernel)

private theorem row32_1296 : Good 32 2 21 438773435515 9050298348379 :=
  .step 986087 row32_1295 row32_1032 (by decide +kernel)

private theorem row32_1297 : Good 32 3 21 506704452149 10464880747871 :=
  .step 986193 row32_1296 row32_1033 (by decide +kernel)

private theorem row32_1298 : Good 32 3 22 503734060827 10906592863205 :=
  .step 987706 row32_1294 row32_1297 (by decide +kernel)

private theorem row32_1299 : Good 32 1 20 340126979920 6665797902144 :=
  .step 984306 (.zero _ _) row32_1034 (by decide +kernel)

private theorem row32_1300 : Good 32 2 20 427335783842 8385366635275 :=
  .step 984418 row32_1299 row32_1035 (by decide +kernel)

private theorem row32_1301 : Good 32 3 20 487246505285 9571876624839 :=
  .step 984566 row32_1300 row32_1091 (by decide +kernel)

private theorem row32_1302 : Good 32 4 20 558100692895 10981415149055 :=
  .step 984714 row32_1301 row32_1084 (by decide +kernel)

private theorem row32_1303 : Good 32 4 21 555496988700 11484901223745 :=
  .step 986298 row32_1297 row32_1302 (by decide +kernel)

private theorem row32_1304 : Good 32 4 22 552878511569 11982900276786 :=
  .step 987807 row32_1298 row32_1303 (by decide +kernel)

private theorem row32_1305 : Good 32 4 23 551346546821 12500613607920 :=
  .step 989248 row32_1291 row32_1304 (by decide +kernel)

private theorem row32_1306 : Good 32 4 24 549736517003 13013421214539 :=
  .step 990626 row32_1292 row32_1305 (by decide +kernel)

private theorem row32_1307 : Good 32 4 25 548140153306 13523378104442 :=
  .step 991948 row32_1288 row32_1306 (by decide +kernel)

private theorem row32_1308 : Good 32 4 24 553067606384 13093164608715 :=
  .step 990657 row32_937 row32_1088 (by decide +kernel)

private theorem row32_1309 : Good 32 1 20 340345341157 6670096201600 :=
  .step 984343 (.zero _ _) row32_947 (by decide +kernel)

private theorem row32_1310 : Good 32 1 21 323097199093 6653939126796 :=
  .step 985910 (.zero _ _) row32_1309 (by decide +kernel)

private theorem row32_1311 : Good 32 2 20 427347031902 8385588988388 :=
  .step 984455 row32_1309 row32_1035 (by decide +kernel)

private theorem row32_1312 : Good 32 2 21 422064539043 8703169227119 :=
  .step 986051 row32_1310 row32_1311 (by decide +kernel)

private theorem row32_1313 : Good 32 3 21 483943975904 9990196404594 :=
  .step 986157 row32_1312 row32_1301 (by decide +kernel)

private theorem row32_1314 : Good 32 1 20 339840104965 6660157752794 :=
  .step 984231 (.zero _ _) row32_1089 (by decide +kernel)

private theorem row32_1315 : Good 32 1 19 357536330427 6651039185334 :=
  .step 982538 (.zero _ _) row32_953 (by decide +kernel)

private theorem row32_1316 : Good 32 1 18 376687645001 6632643817635 :=
  .step 980708 (.zero _ _) row32_765 (by decide +kernel)

private theorem row32_1317 : Good 32 2 18 397128720818 6994911244261 :=
  .step 980916 row32_1316 row32_955 (by decide +kernel)

private theorem row32_1318 : Good 32 2 19 395116014827 7354171605159 :=
  .step 982696 row32_1315 row32_1317 (by decide +kernel)

private theorem row32_1319 : Good 32 2 20 392310589629 7693776363574 :=
  .step 984380 row32_1314 row32_1318 (by decide +kernel)

private theorem row32_1320 : Good 32 1 19 357534810486 6651010880610 :=
  .step 982498 (.zero _ _) row32_1316 (by decide +kernel)

private theorem row32_1321 : Good 32 2 19 376719403947 7009779370505 :=
  .step 982656 row32_1320 row32_1038 (by decide +kernel)

private theorem row32_1322 : Good 32 3 19 469972270862 8759461798152 :=
  .step 982853 row32_1321 row32_1092 (by decide +kernel)

private theorem row32_1323 : Good 32 3 20 466031264049 9151180456390 :=
  .step 984529 row32_1319 row32_1322 (by decide +kernel)

private theorem row32_1324 : Good 32 4 19 536285243750 10010501128359 :=
  .step 983009 row32_1322 row32_1132 (by decide +kernel)

private theorem row32_1325 : Good 32 4 20 532720655589 10475685736841 :=
  .step 984677 row32_1323 row32_1324 (by decide +kernel)

private theorem row32_1326 : Good 32 4 21 530249573614 10956656285717 :=
  .step 986263 row32_1313 row32_1325 (by decide +kernel)

private theorem row32_1327 : Good 32 2 19 358313824251 6665539588332 :=
  .step 982617 (.zero _ _) row32_1124 (by decide +kernel)

private theorem row32_1328 : Good 32 3 19 450508575887 8393393881386 :=
  .step 982813 row32_1327 row32_1125 (by decide +kernel)

private theorem row32_1329 : Good 32 2 18 377189903041 6641506686351 :=
  .step 980791 (.zero _ _) row32_1093 (by decide +kernel)

private theorem row32_1330 : Good 32 3 18 435944483214 7684093025414 :=
  .step 981000 row32_1329 row32_1130 (by decide +kernel)

private theorem row32_1331 : Good 32 4 18 517214872754 9133079747649 :=
  .step 981206 row32_1330 row32_1159 (by decide +kernel)

private theorem row32_1332 : Good 32 4 19 513824710165 9586087728564 :=
  .step 982970 row32_1328 row32_1331 (by decide +kernel)

private theorem row32_1333 : Good 32 2 18 376688466631 6632658298997 :=
  .step 980750 (.zero _ _) row32_1127 (by decide +kernel)

private theorem row32_1334 : Good 32 3 18 397298843833 6997929443427 :=
  .step 980958 row32_1333 row32_1133 (by decide +kernel)

private theorem row32_1335 : Good 32 3 17 398225497806 6616257209912 :=
  .step 979031 (.zero _ _) row32_1134 (by decide +kernel)

private theorem row32_1336 : Good 32 3 16 419413848456 6551932273944 :=
  .step 977027 (.zero _ _) row32_1137 (by decide +kernel)

private theorem row32_1337 : Good 32 4 16 506327669549 7926464815856 :=
  .step 977308 row32_1336 row32_1177 (by decide +kernel)

private theorem row32_1338 : Good 32 4 17 500814110636 8339409408654 :=
  .step 979295 row32_1335 row32_1337 (by decide +kernel)

private theorem row32_1339 : Good 32 4 18 495544048761 8745826744383 :=
  .step 981165 row32_1334 row32_1338 (by decide +kernel)

private theorem row32_1340 : Good 32 3 15 440777955681 6448562827598 :=
  .step 974735 (.zero _ _) row32_1178 (by decide +kernel)

private theorem row32_1341 : Good 32 4 15 488122371753 7150113343340 :=
  .step 975137 row32_1340 row32_1192 (by decide +kernel)

private theorem row32_1342 : Good 32 4 1 941821289196 895059010936 :=
  .step 852022 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1343 : Good 32 4 2 889882376469 1697497224894 :=
  .step 901750 (.zero _ _) row32_1342 (by decide +kernel)

private theorem row32_1344 : Good 32 4 3 841682778600 2415297189624 :=
  .step 919076 (.zero _ _) row32_1343 (by decide +kernel)

private theorem row32_1345 : Good 32 4 4 796607836100 3055531054103 :=
  .step 930156 (.zero _ _) row32_1344 (by decide +kernel)

private theorem row32_1346 : Good 32 4 5 754294515571 3624559798169 :=
  .step 938232 (.zero _ _) row32_1345 (by decide +kernel)

private theorem row32_1347 : Good 32 4 6 714484673439 4128197134686 :=
  .step 944602 (.zero _ _) row32_1346 (by decide +kernel)

private theorem row32_1348 : Good 32 4 7 676974015304 4571785130412 :=
  .step 949869 (.zero _ _) row32_1347 (by decide +kernel)

private theorem row32_1349 : Good 32 4 8 641591291229 4960247227699 :=
  .step 954363 (.zero _ _) row32_1348 (by decide +kernel)

private theorem row32_1350 : Good 32 4 9 608187978433 5298129468137 :=
  .step 958285 (.zero _ _) row32_1349 (by decide +kernel)

private theorem row32_1351 : Good 32 4 10 576632377530 5589633830669 :=
  .step 961765 (.zero _ _) row32_1350 (by decide +kernel)

private theorem row32_1352 : Good 32 4 11 546806058365 5838647838561 :=
  .step 964895 (.zero _ _) row32_1351 (by decide +kernel)

private theorem row32_1353 : Good 32 4 12 518603079921 6048789654323 :=
  .step 967802 (.zero _ _) row32_1352 (by decide +kernel)

private theorem row32_1354 : Good 32 4 13 491922751117 6223368105710 :=
  .step 970403 (.zero _ _) row32_1353 (by decide +kernel)

private theorem row32_1355 : Good 32 4 14 466675643398 6365484896588 :=
  .step 972859 (.zero _ _) row32_1354 (by decide +kernel)

private theorem row32_1356 : Good 32 4 12 518213385041 6044179265322 :=
  .step 967675 (.zero _ _) row32_1215 (by decide +kernel)

private theorem row32_1357 : Good 32 4 13 491550081384 6218591036559 :=
  .step 970287 (.zero _ _) row32_1356 (by decide +kernel)

private theorem row32_1358 : Good 32 4 11 546162286855 5831674714490 :=
  .step 964686 (.zero _ _) row32_1225 (by decide +kernel)

private theorem row32_1359 : Good 32 4 12 517987266583 6041512020395 :=
  .step 967612 (.zero _ _) row32_1358 (by decide +kernel)

private theorem row32_1360 : Good 32 4 1 940662820035 893801217579 :=
  .step 834360 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1361 : Good 32 4 2 888660236772 1694999420724 :=
  .step 899409 (.zero _ _) row32_1360 (by decide +kernel)

private theorem row32_1362 : Good 32 4 3 840463594961 2411632207462 :=
  .step 917801 (.zero _ _) row32_1361 (by decide +kernel)

private theorem row32_1363 : Good 32 4 4 795413880812 3050787676470 :=
  .step 929282 (.zero _ _) row32_1362 (by decide +kernel)

private theorem row32_1364 : Good 32 4 5 753135519773 3618830747904 :=
  .step 937565 (.zero _ _) row32_1363 (by decide +kernel)

private theorem row32_1365 : Good 32 4 6 713359883719 4121542593843 :=
  .step 943926 (.zero _ _) row32_1364 (by decide +kernel)

private theorem row32_1366 : Good 32 4 7 675887045898 4564293601548 :=
  .step 949301 (.zero _ _) row32_1365 (by decide +kernel)

private theorem row32_1367 : Good 32 4 8 640543935533 4952004089912 :=
  .step 953873 (.zero _ _) row32_1366 (by decide +kernel)

private theorem row32_1368 : Good 32 4 9 607183766481 5289241141917 :=
  .step 957940 (.zero _ _) row32_1367 (by decide +kernel)

private theorem row32_1369 : Good 32 4 10 575670700458 5580177042077 :=
  .step 961457 (.zero _ _) row32_1368 (by decide +kernel)

private theorem row32_1370 : Good 32 4 11 545885986528 5828694458489 :=
  .step 964617 (.zero _ _) row32_1369 (by decide +kernel)

private theorem row32_1371 : Good 32 4 10 575316649553 5576714902703 :=
  .step 961380 (.zero _ _) row32_1234 (by decide +kernel)

private theorem row32_1372 : Good 32 4 9 605538018062 5274813363236 :=
  .step 957592 (.zero _ _) row32_1242 (by decide +kernel)

private theorem row32_1373 : Good 32 5 1 942978419612 896466951020 :=
  .step 870380 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1374 : Good 32 5 2 891202678622 1700370350226 :=
  .step 905934 (.zero _ _) row32_1373 (by decide +kernel)

private theorem row32_1375 : Good 32 5 3 843064532571 2419635890730 :=
  .step 921760 (.zero _ _) row32_1374 (by decide +kernel)

private theorem row32_1376 : Good 32 5 4 797992410529 3061218049697 :=
  .step 931831 (.zero _ _) row32_1375 (by decide +kernel)

private theorem row32_1377 : Good 32 5 5 755660657214 3631497534979 :=
  .step 939522 (.zero _ _) row32_1376 (by decide +kernel)

private theorem row32_1378 : Good 32 5 6 715820701377 4136283147993 :=
  .step 945653 (.zero _ _) row32_1377 (by decide +kernel)

private theorem row32_1379 : Good 32 5 7 678273123006 4580916330528 :=
  .step 950756 (.zero _ _) row32_1378 (by decide +kernel)

private theorem row32_1380 : Good 32 5 8 642849551280 4970323001291 :=
  .step 955132 (.zero _ _) row32_1379 (by decide +kernel)

private theorem row32_1381 : Good 32 5 9 640908294429 5594892864123 :=
  .step 958963 row32_1372 row32_1380 (by decide +kernel)

private theorem row32_1382 : Good 32 5 10 637507383497 6200565222938 :=
  .step 962447 row32_1371 row32_1381 (by decide +kernel)

private theorem row32_1383 : Good 32 5 11 632771137168 6784567801377 :=
  .step 965512 row32_1370 row32_1382 (by decide +kernel)

private theorem row32_1384 : Good 32 5 12 626853752853 7344931472436 :=
  .step 968302 row32_1359 row32_1383 (by decide +kernel)

private theorem row32_1385 : Good 32 5 13 619895983798 7880081668842 :=
  .step 970864 row32_1357 row32_1384 (by decide +kernel)

private theorem row32_1386 : Good 32 5 14 612035480568 8388925099761 :=
  .step 973286 row32_1355 row32_1385 (by decide +kernel)

private theorem row32_1387 : Good 32 5 15 605692394684 8905119890946 :=
  .step 975534 row32_1341 row32_1386 (by decide +kernel)

private theorem row32_1388 : Good 32 5 16 600616293303 9429110736737 :=
  .step 977632 row32_1337 row32_1387 (by decide +kernel)

private theorem row32_1389 : Good 32 5 17 595527352615 9942872984155 :=
  .step 979557 row32_1338 row32_1388 (by decide +kernel)

private theorem row32_1390 : Good 32 5 18 590438120482 10446585624080 :=
  .step 981371 row32_1339 row32_1389 (by decide +kernel)

private theorem row32_1391 : Good 32 5 19 586545039003 10962923859555 :=
  .step 983125 row32_1332 row32_1390 (by decide +kernel)

private theorem row32_1392 : Good 32 5 20 583814357663 11494774003012 :=
  .step 984788 row32_1325 row32_1391 (by decide +kernel)

private theorem row32_1393 : Good 32 5 21 581100979123 12021575473953 :=
  .step 986368 row32_1326 row32_1392 (by decide +kernel)

private theorem row32_1394 : Good 32 5 22 579673410584 12571249301258 :=
  .step 987874 row32_1304 row32_1393 (by decide +kernel)

private theorem row32_1395 : Good 32 5 23 578242537523 13118011701951 :=
  .step 989311 row32_1305 row32_1394 (by decide +kernel)

private theorem row32_1396 : Good 32 5 24 576972554986 13665787584773 :=
  .step 990687 row32_1308 row32_1395 (by decide +kernel)

private theorem row32_1397 : Good 32 5 25 575519903027 14206478456843 :=
  .step 992006 row32_1307 row32_1396 (by decide +kernel)

private theorem row32_1398 : Good 32 5 26 575362959234 14777928272882 :=
  .step 993273 row32_1279 row32_1397 (by decide +kernel)

private theorem row32_1399 : Good 32 5 27 575109790027 15346474296249 :=
  .step 994492 row32_1280 row32_1398 (by decide +kernel)

private theorem row32_1400 : Good 32 1 22 307299092443 6635010847270 :=
  .step 987572 (.zero _ _) row32_926 (by decide +kernel)

private theorem row32_1401 : Good 32 1 23 291772221279 6590805163340 :=
  .step 989023 (.zero _ _) row32_1400 (by decide +kernel)

private theorem row32_1402 : Good 32 2 23 440097728437 9958588850881 :=
  .step 989087 row32_1401 row32_1294 (by decide +kernel)

private theorem row32_1403 : Good 32 3 23 500519109147 11336840090952 :=
  .step 989151 row32_1402 row32_1298 (by decide +kernel)

private theorem row32_1404 : Good 32 4 22 528908217248 11457475521377 :=
  .step 987773 row32_1298 row32_1326 (by decide +kernel)

private theorem row32_1405 : Good 32 4 23 527474067907 11953507100792 :=
  .step 989215 row32_1403 row32_1404 (by decide +kernel)

private theorem row32_1406 : Good 32 1 22 307053227605 6629660772830 :=
  .step 987504 (.zero _ _) row32_1027 (by decide +kernel)

private theorem row32_1407 : Good 32 2 22 432108949126 9344017685100 :=
  .step 987605 row32_1406 row32_1296 (by decide +kernel)

private theorem row32_1408 : Good 32 3 22 481321513829 10416818060353 :=
  .step 987673 row32_1407 row32_1313 (by decide +kernel)

private theorem row32_1409 : Good 32 4 22 527774341597 11432634542035 :=
  .step 987740 row32_1408 row32_1326 (by decide +kernel)

private theorem row32_1410 : Good 32 1 21 322889306518 6649639784797 :=
  .step 985874 (.zero _ _) row32_1299 (by decide +kernel)

private theorem row32_1411 : Good 32 2 21 422043148372 8702725208995 :=
  .step 986016 row32_1410 row32_1300 (by decide +kernel)

private theorem row32_1412 : Good 32 3 21 463802473669 9570723903395 :=
  .step 986122 row32_1411 row32_1323 (by decide +kernel)

private theorem row32_1413 : Good 32 4 20 511399651401 10051575897855 :=
  .step 984640 row32_1323 row32_1332 (by decide +kernel)

private theorem row32_1414 : Good 32 4 21 508988243094 10512541965029 :=
  .step 986228 row32_1412 row32_1413 (by decide +kernel)

private theorem row32_1415 : Good 32 1 20 339385528547 6651231627983 :=
  .step 984193 (.zero _ _) row32_1320 (by decide +kernel)

private theorem row32_1416 : Good 32 2 20 374824525470 7349021687185 :=
  .step 984343 row32_1415 row32_1321 (by decide +kernel)

private theorem row32_1417 : Good 32 3 20 446667788583 8767722429177 :=
  .step 984492 row32_1416 row32_1328 (by decide +kernel)

private theorem row32_1418 : Good 32 4 20 510417019280 10032035969979 :=
  .step 984603 row32_1417 row32_1332 (by decide +kernel)

private theorem row32_1419 : Good 32 3 19 431998373361 8045713666597 :=
  .step 982774 row32_1327 row32_1330 (by decide +kernel)

private theorem row32_1420 : Good 32 4 19 492314394368 9180288312472 :=
  .step 982931 row32_1419 row32_1339 (by decide +kernel)

private theorem row32_1421 : Good 32 3 17 398016004788 6612753663392 :=
  .step 978987 (.zero _ _) row32_1336 (by decide +kernel)

private theorem row32_1422 : Good 32 3 18 377746940995 6651355508228 :=
  .step 980875 (.zero _ _) row32_1421 (by decide +kernel)

private theorem row32_1423 : Good 32 4 18 494548394071 8728062575135 :=
  .step 981124 row32_1422 row32_1338 (by decide +kernel)

private theorem row32_1424 : Good 32 3 16 419148278434 6547760796520 :=
  .step 976980 (.zero _ _) row32_1160 (by decide +kernel)

private theorem row32_1425 : Good 32 4 16 484597523130 7581967355117 :=
  .step 977261 row32_1424 row32_1341 (by decide +kernel)

private theorem row32_1426 : Good 32 4 17 480181398552 7991823734360 :=
  .step 979251 row32_1421 row32_1425 (by decide +kernel)

private theorem row32_1427 : Good 32 3 15 441361622500 6457124105743 :=
  .step 974785 (.zero _ _) row32_1161 (by decide +kernel)

private theorem row32_1428 : Good 32 3 16 418799114470 6542284491539 :=
  .step 976933 (.zero _ _) row32_1427 (by decide +kernel)

private theorem row32_1429 : Good 32 3 15 440776774148 6448545520827 :=
  .step 974684 (.zero _ _) row32_1178 (by decide +kernel)

private theorem row32_1430 : Good 32 4 15 465349309117 6812281807708 :=
  .step 975087 row32_1429 row32_1355 (by decide +kernel)

private theorem row32_1431 : Good 32 4 16 462970301725 7239684637617 :=
  .step 977214 row32_1428 row32_1430 (by decide +kernel)

private theorem row32_1432 : Good 32 4 13 491740995168 6221036036308 :=
  .step 970345 (.zero _ _) row32_1204 (by decide +kernel)

private theorem row32_1433 : Good 32 4 14 466501886733 6363083570728 :=
  .step 972805 (.zero _ _) row32_1432 (by decide +kernel)

private theorem row32_1434 : Good 32 4 15 442610204741 6475516625388 :=
  .step 975037 (.zero _ _) row32_1433 (by decide +kernel)

private theorem row32_1435 : Good 32 4 14 466318138947 6360548588130 :=
  .step 972698 (.zero _ _) row32_1357 (by decide +kernel)

private theorem row32_1436 : Good 32 4 13 491334086006 6215829863963 :=
  .step 970229 (.zero _ _) row32_1359 (by decide +kernel)

private theorem row32_1437 : Good 32 4 12 517721713944 6038385837052 :=
  .step 967485 (.zero _ _) row32_1370 (by decide +kernel)

private theorem row32_1438 : Good 32 4 1 939522602308 892637936965 :=
  .step 817637 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1439 : Good 32 4 2 887515042416 1692734501607 :=
  .step 898164 (.zero _ _) row32_1438 (by decide +kernel)

private theorem row32_1440 : Good 32 4 3 839347801076 2408351917860 :=
  .step 917142 (.zero _ _) row32_1439 (by decide +kernel)

private theorem row32_1441 : Good 32 4 4 794337404385 3046582682573 :=
  .step 928835 (.zero _ _) row32_1440 (by decide +kernel)

private theorem row32_1442 : Good 32 4 5 752101801305 3613790146725 :=
  .step 937226 (.zero _ _) row32_1441 (by decide +kernel)

private theorem row32_1443 : Good 32 4 6 712369795377 4115751632929 :=
  .step 943651 (.zero _ _) row32_1442 (by decide +kernel)

private theorem row32_1444 : Good 32 4 7 674940374795 4557833082753 :=
  .step 949071 (.zero _ _) row32_1443 (by decide +kernel)

private theorem row32_1445 : Good 32 4 8 639639822891 4944949776534 :=
  .step 953675 (.zero _ _) row32_1444 (by decide +kernel)

private theorem row32_1446 : Good 32 4 9 606321037079 5281663892420 :=
  .step 957767 (.zero _ _) row32_1445 (by decide +kernel)

private theorem row32_1447 : Good 32 4 10 574847936480 5572142495030 :=
  .step 961302 (.zero _ _) row32_1446 (by decide +kernel)

private theorem row32_1448 : Good 32 4 11 545101668555 5820263360822 :=
  .step 964476 (.zero _ _) row32_1447 (by decide +kernel)

private theorem row32_1449 : Good 32 4 10 574103175437 5564895068289 :=
  .step 961225 (.zero _ _) row32_1372 (by decide +kernel)

private theorem row32_1450 : Good 32 5 1 942871033357 896326630011 :=
  .step 868645 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1451 : Good 32 5 2 891074657250 1700080396150 :=
  .step 905443 (.zero _ _) row32_1450 (by decide +kernel)

private theorem row32_1452 : Good 32 5 3 842929245366 2419198972636 :=
  .step 921473 (.zero _ _) row32_1451 (by decide +kernel)

private theorem row32_1453 : Good 32 5 4 797855015815 3060641443178 :=
  .step 931627 (.zero _ _) row32_1452 (by decide +kernel)

private theorem row32_1454 : Good 32 5 5 755523809764 3630790362323 :=
  .step 939364 (.zero _ _) row32_1453 (by decide +kernel)

private theorem row32_1455 : Good 32 5 6 715685880971 4135455143371 :=
  .step 945523 (.zero _ _) row32_1454 (by decide +kernel)

private theorem row32_1456 : Good 32 5 7 678141295911 4579977970579 :=
  .step 950647 (.zero _ _) row32_1455 (by decide +kernel)

private theorem row32_1457 : Good 32 5 8 642721270022 4969284305123 :=
  .step 955037 (.zero _ _) row32_1456 (by decide +kernel)

private theorem row32_1458 : Good 32 5 9 609278777211 5307923201944 :=
  .step 958879 (.zero _ _) row32_1457 (by decide +kernel)

private theorem row32_1459 : Good 32 5 10 607454661208 5898360327017 :=
  .step 962297 row32_1449 row32_1458 (by decide +kernel)

private theorem row32_1460 : Good 32 5 11 604230975526 6469466568716 :=
  .step 965376 row32_1448 row32_1459 (by decide +kernel)

private theorem row32_1461 : Good 32 5 12 599770944387 7019203334932 :=
  .step 968240 row32_1437 row32_1460 (by decide +kernel)

private theorem row32_1462 : Good 32 5 13 594194446500 7545572144347 :=
  .step 970807 row32_1436 row32_1461 (by decide +kernel)

private theorem row32_1463 : Good 32 5 14 587633463845 8047184161386 :=
  .step 973180 row32_1435 row32_1462 (by decide +kernel)

private theorem row32_1464 : Good 32 5 15 580209038941 8522981613062 :=
  .step 975435 row32_1434 row32_1463 (by decide +kernel)

private theorem row32_1465 : Good 32 5 16 574219298999 9007075757423 :=
  .step 977540 row32_1431 row32_1464 (by decide +kernel)

private theorem row32_1466 : Good 32 5 17 569423876453 9499611508945 :=
  .step 979470 row32_1426 row32_1465 (by decide +kernel)

private theorem row32_1467 : Good 32 5 18 565612501888 10000346953579 :=
  .step 981330 row32_1423 row32_1466 (by decide +kernel)

private theorem row32_1468 : Good 32 5 19 561887749613 10495187429161 :=
  .step 983087 row32_1420 row32_1467 (by decide +kernel)

private theorem row32_1469 : Good 32 5 20 559276383409 11004859600621 :=
  .step 984751 row32_1418 row32_1468 (by decide +kernel)

private theorem row32_1470 : Good 32 5 21 556728900770 11510694251427 :=
  .step 986333 row32_1414 row32_1469 (by decide +kernel)

private theorem row32_1471 : Good 32 5 22 555264253202 12035232956781 :=
  .step 987840 row32_1409 row32_1470 (by decide +kernel)

private theorem row32_1472 : Good 32 5 23 553860447580 12558258684777 :=
  .step 989280 row32_1405 row32_1471 (by decide +kernel)

private theorem row32_1473 : Good 32 2 19 358012994576 6659924553901 :=
  .step 982577 (.zero _ _) row32_1329 (by decide +kernel)

private theorem row32_1474 : Good 32 3 19 395301796295 7357652525111 :=
  .step 982735 row32_1473 row32_1334 (by decide +kernel)

private theorem row32_1475 : Good 32 4 19 490449130468 9145131126455 :=
  .step 982892 row32_1474 row32_1339 (by decide +kernel)

private theorem row32_1476 : Good 32 4 18 474965942985 8378706937317 :=
  .step 981082 row32_1422 row32_1426 (by decide +kernel)

private theorem row32_1477 : Good 32 3 17 397430810799 6602988559371 :=
  .step 978899 (.zero _ _) row32_1428 (by decide +kernel)

private theorem row32_1478 : Good 32 4 17 459627152208 7646114652781 :=
  .step 979164 row32_1477 row32_1431 (by decide +kernel)

private theorem row32_1479 : Good 32 4 15 442434705494 6472921610833 :=
  .step 974987 (.zero _ _) row32_1435 (by decide +kernel)

private theorem row32_1480 : Good 32 4 16 419821470424 6558349074312 :=
  .step 977121 (.zero _ _) row32_1479 (by decide +kernel)

private theorem row32_1481 : Good 32 4 14 466111902557 6357708187803 :=
  .step 972644 (.zero _ _) row32_1436 (by decide +kernel)

private theorem row32_1482 : Good 32 4 15 442237847068 6470015389301 :=
  .step 974936 (.zero _ _) row32_1481 (by decide +kernel)

private theorem row32_1483 : Good 32 4 11 545548205459 5825058940639 :=
  .step 964547 (.zero _ _) row32_1371 (by decide +kernel)

private theorem row32_1484 : Good 32 4 12 517399594262 6034601279952 :=
  .step 967421 (.zero _ _) row32_1483 (by decide +kernel)

private theorem row32_1485 : Good 32 4 13 490773606914 6208685345625 :=
  .step 970112 (.zero _ _) row32_1484 (by decide +kernel)

private theorem row32_1486 : Good 32 4 12 516974332528 6029614897109 :=
  .step 967357 (.zero _ _) row32_1448 (by decide +kernel)

private theorem row32_1487 : Good 32 4 11 544393401454 5812673976960 :=
  .step 964406 (.zero _ _) row32_1449 (by decide +kernel)

private theorem row32_1488 : Good 32 5 1 942632666118 896023384800 :=
  .step 864817 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1489 : Good 32 5 2 890794791392 1699456199789 :=
  .step 904434 (.zero _ _) row32_1488 (by decide +kernel)

private theorem row32_1490 : Good 32 5 3 842635776651 2418261384622 :=
  .step 920892 (.zero _ _) row32_1489 (by decide +kernel)

private theorem row32_1491 : Good 32 5 4 797558325116 3059406634477 :=
  .step 931214 (.zero _ _) row32_1490 (by decide +kernel)

private theorem row32_1492 : Good 32 5 5 755229248434 3629278456114 :=
  .step 939045 (.zero _ _) row32_1491 (by decide +kernel)

private theorem row32_1493 : Good 32 5 6 715396475863 4133687864887 :=
  .step 945263 (.zero _ _) row32_1492 (by decide +kernel)

private theorem row32_1494 : Good 32 5 7 677858841582 4577977321169 :=
  .step 950427 (.zero _ _) row32_1493 (by decide +kernel)

private theorem row32_1495 : Good 32 5 8 642446856361 4967072000462 :=
  .step 954846 (.zero _ _) row32_1494 (by decide +kernel)

private theorem row32_1496 : Good 32 5 9 609013056007 5305520317463 :=
  .step 958710 (.zero _ _) row32_1495 (by decide +kernel)

private theorem row32_1497 : Good 32 5 10 577426509947 5597527934703 :=
  .step 962146 (.zero _ _) row32_1496 (by decide +kernel)

private theorem row32_1498 : Good 32 5 11 575718563423 6155742066557 :=
  .step 965307 row32_1487 row32_1497 (by decide +kernel)

private theorem row32_1499 : Good 32 5 12 572689605343 6694511052604 :=
  .step 968116 row32_1486 row32_1498 (by decide +kernel)

private theorem row32_1500 : Good 32 5 13 568476501660 7211817456927 :=
  .step 970692 row32_1485 row32_1499 (by decide +kernel)

private theorem row32_1501 : Good 32 5 14 563224178314 7706261785310 :=
  .step 973126 row32_1481 row32_1500 (by decide +kernel)

private theorem row32_1502 : Good 32 5 15 557029720653 8176274146134 :=
  .step 975336 row32_1482 row32_1501 (by decide +kernel)

private theorem row32_1503 : Good 32 5 16 550019103209 8621105728829 :=
  .step 977447 row32_1480 row32_1502 (by decide +kernel)

private theorem row32_1504 : Good 32 5 17 545409407778 9092746695386 :=
  .step 979426 row32_1478 row32_1503 (by decide +kernel)

private theorem row32_1505 : Good 32 5 18 541823493294 9573638364401 :=
  .step 981289 row32_1476 row32_1504 (by decide +kernel)

private theorem row32_1506 : Good 32 5 19 539212730382 10065900196507 :=
  .step 983048 row32_1475 row32_1505 (by decide +kernel)

private theorem row32_1507 : Good 32 3 17 397763071627 6608529590201 :=
  .step 978943 (.zero _ _) row32_1424 (by decide +kernel)

private theorem row32_1508 : Good 32 3 18 377506065307 6647093427325 :=
  .step 980833 (.zero _ _) row32_1507 (by decide +kernel)

private theorem row32_1509 : Good 32 4 18 455445787086 8030990023416 :=
  .step 981041 row32_1508 row32_1478 (by decide +kernel)

private theorem row32_1510 : Good 32 3 16 418244234275 6533595243961 :=
  .step 976885 (.zero _ _) row32_1340 (by decide +kernel)

private theorem row32_1511 : Good 32 3 17 396903311159 6594204442618 :=
  .step 978854 (.zero _ _) row32_1510 (by decide +kernel)

private theorem row32_1512 : Good 32 3 16 418242084380 6533561612577 :=
  .step 976838 (.zero _ _) row32_1429 (by decide +kernel)

private theorem row32_1513 : Good 32 4 16 441364785072 6898280428948 :=
  .step 977168 row32_1512 row32_1434 (by decide +kernel)

private theorem row32_1514 : Good 32 4 17 439096722078 7301315317558 :=
  .step 979120 row32_1511 row32_1513 (by decide +kernel)

private theorem row32_1515 : Good 32 5 17 544362186941 9075019499435 :=
  .step 979383 row32_1514 row32_1503 (by decide +kernel)

private theorem row32_1516 : Good 32 5 18 539835726470 9538008296791 :=
  .step 981247 row32_1509 row32_1515 (by decide +kernel)

private theorem row32_1517 : Good 32 4 17 398404657431 6619257680295 :=
  .step 979075 (.zero _ _) row32_1480 (by decide +kernel)

private theorem row32_1518 : Good 32 4 16 419633641907 6555389888103 :=
  .step 977074 (.zero _ _) row32_1482 (by decide +kernel)

private theorem row32_1519 : Good 32 4 13 491080660761 6212596150368 :=
  .step 970170 (.zero _ _) row32_1437 (by decide +kernel)

private theorem row32_1520 : Good 32 4 14 465870134268 6354384097236 :=
  .step 972589 (.zero _ _) row32_1519 (by decide +kernel)

private theorem row32_1521 : Good 32 4 15 442007300917 6466617252689 :=
  .step 974886 (.zero _ _) row32_1520 (by decide +kernel)

private theorem row32_1522 : Good 32 4 14 465577516475 6350367750901 :=
  .step 972535 (.zero _ _) row32_1485 (by decide +kernel)

private theorem row32_1523 : Good 32 4 13 490368694820 6203537683335 :=
  .step 970053 (.zero _ _) row32_1486 (by decide +kernel)

private theorem row32_1524 : Good 32 4 10 574100756844 5564871569193 :=
  .step 961147 (.zero _ _) row32_1372 (by decide +kernel)

private theorem row32_1525 : Good 32 4 11 544389063046 5812627569490 :=
  .step 964336 (.zero _ _) row32_1524 (by decide +kernel)

private theorem row32_1526 : Good 32 4 12 516296734906 6021686162645 :=
  .step 967293 (.zero _ _) row32_1525 (by decide +kernel)

private theorem row32_1527 : Good 32 5 1 942499168969 895858050602 :=
  .step 862687 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1528 : Good 32 5 2 890640621989 1699117566300 :=
  .step 903917 (.zero _ _) row32_1527 (by decide +kernel)

private theorem row32_1529 : Good 32 5 3 842475346920 2417754300311 :=
  .step 920597 (.zero _ _) row32_1528 (by decide +kernel)

private theorem row32_1530 : Good 32 5 4 797396901606 3058740314757 :=
  .step 931005 (.zero _ _) row32_1529 (by decide +kernel)

private theorem row32_1531 : Good 32 5 5 755069520301 3628464088737 :=
  .step 938884 (.zero _ _) row32_1530 (by decide +kernel)

private theorem row32_1532 : Good 32 5 6 715239943528 4132737368201 :=
  .step 945132 (.zero _ _) row32_1531 (by decide +kernel)

private theorem row32_1533 : Good 32 5 7 677706369147 4576902602155 :=
  .step 950316 (.zero _ _) row32_1532 (by decide +kernel)

private theorem row32_1534 : Good 32 5 8 642298975348 4965884904330 :=
  .step 954750 (.zero _ _) row32_1533 (by decide +kernel)

private theorem row32_1535 : Good 32 5 9 608870094385 5304232483308 :=
  .step 958626 (.zero _ _) row32_1534 (by decide +kernel)

private theorem row32_1536 : Good 32 5 10 577288597808 5596150048141 :=
  .step 962070 (.zero _ _) row32_1535 (by decide +kernel)

private theorem row32_1537 : Good 32 5 11 547436403589 5845527697989 :=
  .step 965170 (.zero _ _) row32_1536 (by decide +kernel)

private theorem row32_1538 : Good 32 5 12 545830687225 6373414489429 :=
  .step 968053 row32_1526 row32_1537 (by decide +kernel)

private theorem row32_1539 : Good 32 5 13 542978007100 6881793915743 :=
  .step 970635 row32_1523 row32_1538 (by decide +kernel)

private theorem row32_1540 : Good 32 5 14 539006180685 7368851050694 :=
  .step 973020 row32_1522 row32_1539 (by decide +kernel)

private theorem row32_1541 : Good 32 5 15 534039630542 7833195381246 :=
  .step 975286 row32_1521 row32_1540 (by decide +kernel)

private theorem row32_1542 : Good 32 5 16 528193560513 8273757372599 :=
  .step 977354 row32_1518 row32_1541 (by decide +kernel)

private theorem row32_1543 : Good 32 5 17 521574190699 8689751889983 :=
  .step 979339 row32_1517 row32_1542 (by decide +kernel)

private theorem row32_1544 : Good 32 4 15 441728511098 6462514588164 :=
  .step 974836 (.zero _ _) row32_1522 (by decide +kernel)

private theorem row32_1545 : Good 32 4 14 465192066218 6345086294178 :=
  .step 972481 (.zero _ _) row32_1523 (by decide +kernel)

private theorem row32_1546 : Good 32 4 13 489722903017 6195343390501 :=
  .step 969935 (.zero _ _) row32_1526 (by decide +kernel)

private theorem row32_1547 : Good 32 5 1 942194580441 895491371820 :=
  .step 857864 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1548 : Good 32 5 2 890295117448 1698370637280 :=
  .step 902854 (.zero _ _) row32_1547 (by decide +kernel)

private theorem row32_1549 : Good 32 5 3 842118875665 2416639986538 :=
  .step 919998 (.zero _ _) row32_1548 (by decide +kernel)

private theorem row32_1550 : Good 32 5 4 797040210277 3057280421670 :=
  .step 930584 (.zero _ _) row32_1549 (by decide +kernel)

private theorem row32_1551 : Good 32 5 5 754717933088 3626683838162 :=
  .step 938560 (.zero _ _) row32_1550 (by decide +kernel)

private theorem row32_1552 : Good 32 5 6 714896365924 4130663148027 :=
  .step 944868 (.zero _ _) row32_1551 (by decide +kernel)

private theorem row32_1553 : Good 32 5 7 677372478196 4574560877335 :=
  .step 950093 (.zero _ _) row32_1552 (by decide +kernel)

private theorem row32_1554 : Good 32 5 8 641975747327 4963301623802 :=
  .step 954557 (.zero _ _) row32_1553 (by decide +kernel)

private theorem row32_1555 : Good 32 5 9 608558071221 5301432714959 :=
  .step 958456 (.zero _ _) row32_1554 (by decide +kernel)

private theorem row32_1556 : Good 32 5 10 576988029860 5593157684169 :=
  .step 961918 (.zero _ _) row32_1555 (by decide +kernel)

private theorem row32_1557 : Good 32 5 11 547147361654 5842365520385 :=
  .step 965033 (.zero _ _) row32_1556 (by decide +kernel)

private theorem row32_1558 : Good 32 5 12 518930263745 6052676249180 :=
  .step 967928 (.zero _ _) row32_1557 (by decide +kernel)

private theorem row32_1559 : Good 32 5 13 517427816750 6551913870105 :=
  .step 970519 row32_1546 row32_1558 (by decide +kernel)

private theorem row32_1560 : Good 32 5 14 514747184419 7031641780283 :=
  .step 972966 row32_1545 row32_1559 (by decide +kernel)

private theorem row32_1561 : Good 32 5 15 511008293914 7490235478512 :=
  .step 975237 row32_1544 row32_1560 (by decide +kernel)

private theorem row32_1562 : Good 32 4 14 464578106259 6336688708020 :=
  .step 972427 (.zero _ _) row32_1546 (by decide +kernel)

private theorem row32_1563 : Good 32 5 1 942018374029 895285166008 :=
  .step 855097 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1564 : Good 32 5 2 890098894058 1697953055490 :=
  .step 902307 (.zero _ _) row32_1563 (by decide +kernel)

private theorem row32_1565 : Good 32 5 3 841918211344 2416019541992 :=
  .step 919694 (.zero _ _) row32_1564 (by decide +kernel)

private theorem row32_1566 : Good 32 5 4 796840522071 3056469934948 :=
  .step 930371 (.zero _ _) row32_1565 (by decide +kernel)

private theorem row32_1567 : Good 32 5 5 754521846247 3625697672378 :=
  .step 938396 (.zero _ _) row32_1566 (by decide +kernel)

private theorem row32_1568 : Good 32 5 6 714705316440 4129516322529 :=
  .step 944735 (.zero _ _) row32_1567 (by decide +kernel)

private theorem row32_1569 : Good 32 5 7 677187266022 4573268285124 :=
  .step 949981 (.zero _ _) row32_1568 (by decide +kernel)

private theorem row32_1570 : Good 32 5 8 641796805215 4961877677725 :=
  .step 954460 (.zero _ _) row32_1569 (by decide +kernel)

private theorem row32_1571 : Good 32 5 9 608385601983 5299891128878 :=
  .step 958370 (.zero _ _) row32_1570 (by decide +kernel)

private theorem row32_1572 : Good 32 5 10 576822143352 5591511921456 :=
  .step 961842 (.zero _ _) row32_1571 (by decide +kernel)

private theorem row32_1573 : Good 32 5 11 546988031643 5840627950456 :=
  .step 964964 (.zero _ _) row32_1572 (by decide +kernel)

private theorem row32_1574 : Good 32 5 12 518777409123 6050858530089 :=
  .step 967865 (.zero _ _) row32_1573 (by decide +kernel)

private theorem row32_1575 : Good 32 5 13 492089624726 6225513333833 :=
  .step 970461 (.zero _ _) row32_1574 (by decide +kernel)

private theorem row32_1576 : Good 32 5 14 490677716666 6697772988571 :=
  .step 972913 row32_1562 row32_1575 (by decide +kernel)

private theorem row32_1577 : Good 32 5 1 941597790994 894807632245 :=
  .step 848560 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1578 : Good 32 5 2 889640281091 1696993069717 :=
  .step 901182 (.zero _ _) row32_1577 (by decide +kernel)

private theorem row32_1579 : Good 32 5 3 841438269566 2414552763382 :=
  .step 918763 (.zero _ _) row32_1578 (by decide +kernel)

private theorem row32_1580 : Good 32 5 4 796366515341 3054563042347 :=
  .step 929940 (.zero _ _) row32_1579 (by decide +kernel)

private theorem row32_1581 : Good 32 5 5 754058925200 3623386168139 :=
  .step 938066 (.zero _ _) row32_1580 (by decide +kernel)

private theorem row32_1582 : Good 32 5 6 714250778861 4126804340672 :=
  .step 944333 (.zero _ _) row32_1581 (by decide +kernel)

private theorem row32_1583 : Good 32 5 7 676743944860 4570190581048 :=
  .step 949643 (.zero _ _) row32_1582 (by decide +kernel)

private theorem row32_1584 : Good 32 5 8 641366394942 4958468517731 :=
  .step 954168 (.zero _ _) row32_1583 (by decide +kernel)

private theorem row32_1585 : Good 32 5 9 607971950064 5296209043077 :=
  .step 958199 (.zero _ _) row32_1584 (by decide +kernel)

private theorem row32_1586 : Good 32 5 10 576425194184 5587588449857 :=
  .step 961689 (.zero _ _) row32_1585 (by decide +kernel)

private theorem row32_1587 : Good 32 5 11 546607540298 5836492577864 :=
  .step 964825 (.zero _ _) row32_1586 (by decide +kernel)

private theorem row32_1588 : Good 32 5 12 518413060268 6046539247206 :=
  .step 967739 (.zero _ _) row32_1587 (by decide +kernel)

private theorem row32_1589 : Good 32 5 1 941339832254 894523366183 :=
  .step 844597 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1590 : Good 32 5 2 889365005918 1696426101948 :=
  .step 900603 (.zero _ _) row32_1589 (by decide +kernel)

private theorem row32_1591 : Good 32 5 3 841162178938 2413718490421 :=
  .step 918446 (.zero _ _) row32_1590 (by decide +kernel)

private theorem row32_1592 : Good 32 5 4 796095214682 3053480989920 :=
  .step 929722 (.zero _ _) row32_1591 (by decide +kernel)

private theorem row32_1593 : Good 32 5 5 753794949822 3622077208329 :=
  .step 937900 (.zero _ _) row32_1592 (by decide +kernel)

private theorem row32_1594 : Good 32 5 6 713995349920 4125289266598 :=
  .step 944198 (.zero _ _) row32_1593 (by decide +kernel)

private theorem row32_1595 : Good 32 5 7 676497701420 4568489745706 :=
  .step 949530 (.zero _ _) row32_1594 (by decide +kernel)

private theorem row32_1596 : Good 32 5 8 641129581487 4956601185874 :=
  .step 954070 (.zero _ _) row32_1595 (by decide +kernel)

private theorem row32_1597 : Good 32 5 9 607744626587 5294193623585 :=
  .step 958113 (.zero _ _) row32_1596 (by decide +kernel)

private theorem row32_1598 : Good 32 5 10 576207272091 5585442251948 :=
  .step 961612 (.zero _ _) row32_1597 (by decide +kernel)

private theorem row32_1599 : Good 32 5 11 546398869513 5834232076379 :=
  .step 964756 (.zero _ _) row32_1598 (by decide +kernel)

private theorem row32_1600 : Good 32 5 1 941034961432 894194348470 :=
  .step 839958 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1601 : Good 32 5 2 889044734489 1695773773564 :=
  .step 900012 (.zero _ _) row32_1600 (by decide +kernel)

private theorem row32_1602 : Good 32 5 3 840843332463 2412762308078 :=
  .step 918125 (.zero _ _) row32_1601 (by decide +kernel)

private theorem row32_1603 : Good 32 5 4 795783405663 3052244526190 :=
  .step 929503 (.zero _ _) row32_1602 (by decide +kernel)

private theorem row32_1604 : Good 32 5 5 753492578597 3620584820653 :=
  .step 937733 (.zero _ _) row32_1603 (by decide +kernel)

private theorem row32_1605 : Good 32 5 6 713703515062 4123564981636 :=
  .step 944062 (.zero _ _) row32_1604 (by decide +kernel)

private theorem row32_1606 : Good 32 5 7 676216928908 4566556898842 :=
  .step 949416 (.zero _ _) row32_1605 (by decide +kernel)

private theorem row32_1607 : Good 32 5 8 640860046194 4954482068434 :=
  .step 953972 (.zero _ _) row32_1606 (by decide +kernel)

private theorem row32_1608 : Good 32 5 9 607486286926 5291909209176 :=
  .step 958027 (.zero _ _) row32_1607 (by decide +kernel)

private theorem row32_1609 : Good 32 5 10 575959944869 5583012205297 :=
  .step 961535 (.zero _ _) row32_1608 (by decide +kernel)

private theorem row32_1610 : Good 32 5 1 940185785343 893308172981 :=
  .step 827286 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1611 : Good 32 5 2 888175921942 1694035136240 :=
  .step 898793 (.zero _ _) row32_1610 (by decide +kernel)

private theorem row32_1612 : Good 32 5 3 839989309918 2410231599516 :=
  .step 917474 (.zero _ _) row32_1611 (by decide +kernel)

private theorem row32_1613 : Good 32 5 4 794954790255 3048988272116 :=
  .step 929059 (.zero _ _) row32_1612 (by decide +kernel)

private theorem row32_1614 : Good 32 5 5 752693618250 3616670087464 :=
  .step 937396 (.zero _ _) row32_1613 (by decide +kernel)

private theorem row32_1615 : Good 32 5 6 712935854882 4119056847166 :=
  .step 943789 (.zero _ _) row32_1614 (by decide +kernel)

private theorem row32_1616 : Good 32 5 7 675480992321 4561517111673 :=
  .step 949186 (.zero _ _) row32_1615 (by decide +kernel)

private theorem row32_1617 : Good 32 5 8 640155640476 4948969268814 :=
  .step 953774 (.zero _ _) row32_1616 (by decide +kernel)

private theorem row32_1618 : Good 32 5 9 606812856736 5285978546800 :=
  .step 957854 (.zero _ _) row32_1617 (by decide +kernel)

private theorem row32_1619 : Good 32 5 1 938435222834 891564189292 :=
  .step 802266 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1620 : Good 32 5 2 886452700645 1690668463755 :=
  .step 897521 (.zero _ _) row32_1619 (by decide +kernel)

private theorem row32_1621 : Good 32 5 3 838326489959 2405383116766 :=
  .step 916807 (.zero _ _) row32_1620 (by decide +kernel)

private theorem row32_1622 : Good 32 5 4 793350102489 3042759000523 :=
  .step 928382 (.zero _ _) row32_1621 (by decide +kernel)

private theorem row32_1623 : Good 32 5 5 751152415620 3609192741274 :=
  .step 936884 (.zero _ _) row32_1622 (by decide +kernel)

private theorem row32_1624 : Good 32 5 6 711465066514 4110490459075 :=
  .step 943513 (.zero _ _) row32_1623 (by decide +kernel)

private theorem row32_1625 : Good 32 5 7 674078852876 4551982785282 :=
  .step 948955 (.zero _ _) row32_1624 (by decide +kernel)

private theorem row32_1626 : Good 32 5 8 638819856260 4938579777528 :=
  .step 953575 (.zero _ _) row32_1625 (by decide +kernel)

private theorem row32_1627 : Good 32 6 1 943174075649 896729220224 :=
  .step 873558 (.zero _ _) (.last _) (by decide +kernel)

private theorem row32_1628 : Good 32 6 2 891439350022 1700914407833 :=
  .step 906893 (.zero _ _) row32_1627 (by decide +kernel)

private theorem row32_1629 : Good 32 6 3 843316324299 2420457654983 :=
  .step 922325 (.zero _ _) row32_1628 (by decide +kernel)

private theorem row32_1630 : Good 32 6 4 798249281126 3062304848073 :=
  .step 932236 (.zero _ _) row32_1629 (by decide +kernel)

private theorem row32_1631 : Good 32 6 5 755917341404 3632832782559 :=
  .step 939837 (.zero _ _) row32_1630 (by decide +kernel)

private theorem row32_1632 : Good 32 6 6 716074109964 4137848185834 :=
  .step 945910 (.zero _ _) row32_1631 (by decide +kernel)

private theorem row32_1633 : Good 32 6 7 678521398180 4582692145304 :=
  .step 950974 (.zero _ _) row32_1632 (by decide +kernel)

private theorem row32_1634 : Good 32 6 8 676448329583 5243568598407 :=
  .step 955321 row32_1626 row32_1633 (by decide +kernel)

private theorem row32_1635 : Good 32 6 9 672825910069 5885779029230 :=
  .step 959130 row32_1618 row32_1634 (by decide +kernel)

private theorem row32_1636 : Good 32 6 10 667804170312 6506463249210 :=
  .step 962596 row32_1609 row32_1635 (by decide +kernel)

private theorem row32_1637 : Good 32 6 11 661529116701 7103252085702 :=
  .step 965647 row32_1599 row32_1636 (by decide +kernel)

private theorem row32_1638 : Good 32 6 12 654152036134 7674371227867 :=
  .step 968426 row32_1588 row32_1637 (by decide +kernel)

private theorem row32_1639 : Good 32 6 13 645819634963 8218547353409 :=
  .step 971035 row32_1575 row32_1638 (by decide +kernel)

private theorem row32_1640 : Good 32 6 14 637861365536 8751666535852 :=
  .step 973391 row32_1576 row32_1639 (by decide +kernel)

private theorem row32_1641 : Good 32 6 15 631368093031 9291191348940 :=
  .step 975583 row32_1561 row32_1640 (by decide +kernel)

private theorem row32_1642 : Good 32 6 16 626097600875 9837543688825 :=
  .step 977678 row32_1542 row32_1641 (by decide +kernel)

private theorem row32_1643 : Good 32 6 17 620768145521 10372501822890 :=
  .step 979600 row32_1543 row32_1642 (by decide +kernel)

private theorem row32_1644 : Good 32 6 18 616648945709 10918743260009 :=
  .step 981453 row32_1516 row32_1643 (by decide +kernel)

private theorem row32_1645 : Good 32 6 19 612714350008 11460353471143 :=
  .step 983203 row32_1506 row32_1644 (by decide +kernel)

private theorem row32_1646 : Good 32 6 20 610003466186 12018662760475 :=
  .step 984862 row32_1469 row32_1645 (by decide +kernel)

private theorem row32_1647 : Good 32 6 21 607304970770 12571860127284 :=
  .step 986438 row32_1470 row32_1646 (by decide +kernel)

private theorem row32_1648 : Good 32 6 22 604672694379 13121162045675 :=
  .step 987907 row32_1471 row32_1647 (by decide +kernel)

private theorem row32_1649 : Good 32 6 23 602106097426 13666748210056 :=
  .step 989343 row32_1472 row32_1648 (by decide +kernel)

private theorem row32_1650 : Good 32 6 24 600838240468 14238390215100 :=
  .step 990718 row32_1396 row32_1649 (by decide +kernel)

private theorem row32_1651 : Good 32 6 25 599562672906 14807317386939 :=
  .step 992036 row32_1397 row32_1650 (by decide +kernel)

private theorem row32_1652 : Good 32 6 26 598344938657 15375208615226 :=
  .step 993302 row32_1398 row32_1651 (by decide +kernel)

private theorem row32_1653 : Good 32 6 27 597177100349 15942020663148 :=
  .step 994519 row32_1399 row32_1652 (by decide +kernel)

private theorem row32_1654 : Good 32 6 28 597150365474 16538451842563 :=
  .step 995693 row32_1270 row32_1653 (by decide +kernel)

private theorem row32_1655 : Good 32 6 29 597111010104 17134465267865 :=
  .step 996825 row32_1271 row32_1654 (by decide +kernel)

private theorem row32_1656 : Good 32 6 30 597056070362 17729934766721 :=
  .step 997918 row32_1272 row32_1655 (by decide +kernel)

theorem certificate32 : Good 32 6 31 596982352556 18324715236603 :=
  .step 998976 row32_1273 row32_1656 (by decide +kernel)

private theorem row34_2 : Good 34 1 1 943526869012 897028112194 :=
  .step 879344 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_3 : Good 34 1 2 891979994979 1701597081345 :=
  .step 910750 (.zero _ _) row34_2 (by decide +kernel)

private theorem row34_4 : Good 34 1 3 843961354985 2421505613158 :=
  .step 925037 (.zero _ _) row34_3 (by decide +kernel)

private theorem row34_5 : Good 34 1 4 798961276338 3063708731395 :=
  .step 934456 (.zero _ _) row34_4 (by decide +kernel)

private theorem row34_6 : Good 34 1 5 756663008679 3634530903322 :=
  .step 941513 (.zero _ _) row34_5 (by decide +kernel)

private theorem row34_7 : Good 34 1 6 716834560529 4139794594249 :=
  .step 947266 (.zero _ _) row34_6 (by decide +kernel)

private theorem row34_8 : Good 34 1 7 679282528980 4584836208685 :=
  .step 952058 (.zero _ _) row34_7 (by decide +kernel)

private theorem row34_9 : Good 34 1 8 643840072877 4974558364269 :=
  .step 956094 (.zero _ _) row34_8 (by decide +kernel)

private theorem row34_10 : Good 34 1 9 610366567894 5313531891814 :=
  .step 959701 (.zero _ _) row34_9 (by decide +kernel)

private theorem row34_11 : Good 34 1 10 578733637376 5605965615445 :=
  .step 962910 (.zero _ _) row34_10 (by decide +kernel)

private theorem row34_12 : Good 34 1 11 548826787773 5855771837657 :=
  .step 965853 (.zero _ _) row34_11 (by decide +kernel)

private theorem row34_13 : Good 34 1 12 520538380311 6066539829040 :=
  .step 968480 (.zero _ _) row34_12 (by decide +kernel)

private theorem row34_14 : Good 34 1 13 493771281416 6241609555856 :=
  .step 970892 (.zero _ _) row34_13 (by decide +kernel)

private theorem row34_15 : Good 34 1 14 468435773893 6384073788194 :=
  .step 973121 (.zero _ _) row34_14 (by decide +kernel)

private theorem row34_16 : Good 34 1 15 444449576788 6496809895776 :=
  .step 975231 (.zero _ _) row34_15 (by decide +kernel)

private theorem row34_17 : Good 34 1 16 421734330430 6582455987714 :=
  .step 977165 (.zero _ _) row34_16 (by decide +kernel)

private theorem row34_18 : Good 34 1 17 400218662491 6643478966303 :=
  .step 979014 (.zero _ _) row34_17 (by decide +kernel)

private theorem row34_19 : Good 34 1 18 379835061077 6682149766934 :=
  .step 980755 (.zero _ _) row34_18 (by decide +kernel)

private theorem row34_20 : Good 34 1 19 360519806481 6700558619740 :=
  .step 982370 (.zero _ _) row34_19 (by decide +kernel)

private theorem row34_21 : Good 34 1 20 342214355997 6700659385274 :=
  .step 983930 (.zero _ _) row34_20 (by decide +kernel)

private theorem row34_22 : Good 34 1 21 324863175121 6684247800865 :=
  .step 985412 (.zero _ _) row34_21 (by decide +kernel)

private theorem row34_23 : Good 34 1 22 308413724628 6652974503478 :=
  .step 986799 (.zero _ _) row34_22 (by decide +kernel)

private theorem row34_24 : Good 34 1 23 292817448501 6608381225671 :=
  .step 988149 (.zero _ _) row34_23 (by decide +kernel)

private theorem row34_25 : Good 34 1 24 278028224631 6551882201449 :=
  .step 989441 (.zero _ _) row34_24 (by decide +kernel)

private theorem row34_26 : Good 34 1 25 264002630791 6484781852071 :=
  .step 990680 (.zero _ _) row34_25 (by decide +kernel)

private theorem row34_27 : Good 34 1 26 250699741750 6408282019592 :=
  .step 991869 (.zero _ _) row34_26 (by decide +kernel)

private theorem row34_28 : Good 34 1 27 238081007911 6323490312226 :=
  .step 993014 (.zero _ _) row34_27 (by decide +kernel)

private theorem row34_29 : Good 34 1 28 226110042211 6231425263437 :=
  .step 994116 (.zero _ _) row34_28 (by decide +kernel)

private theorem row34_30 : Good 34 1 29 214752534070 6133023993126 :=
  .step 995180 (.zero _ _) row34_29 (by decide +kernel)

private theorem row34_31 : Good 34 1 30 203976076016 6029146816162 :=
  .step 996207 (.zero _ _) row34_30 (by decide +kernel)

private theorem row34_32 : Good 34 1 31 193750080782 5920583688339 :=
  .step 997201 (.zero _ _) row34_31 (by decide +kernel)

private theorem row34_33 : Good 34 1 32 184045641039 5808058382796 :=
  .step 998163 (.zero _ _) row34_32 (by decide +kernel)

private theorem row34_34 : Good 34 1 33 174835440517 5692233576376 :=
  .step 999095 (.zero _ _) row34_33 (by decide +kernel)

private theorem row34_35 : Good 34 1 1 943456126647 896931829248 :=
  .step 878178 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_36 : Good 34 1 2 891893742352 1701396897486 :=
  .step 910388 (.zero _ _) row34_35 (by decide +kernel)

private theorem row34_37 : Good 34 1 3 843869135405 2421202721372 :=
  .step 924821 (.zero _ _) row34_36 (by decide +kernel)

private theorem row34_38 : Good 34 1 4 798866907321 3063307547795 :=
  .step 934301 (.zero _ _) row34_37 (by decide +kernel)

private theorem row34_39 : Good 34 1 5 756568530005 3634037647124 :=
  .step 941393 (.zero _ _) row34_38 (by decide +kernel)

private theorem row34_40 : Good 34 1 6 716741151443 4139216041891 :=
  .step 947168 (.zero _ _) row34_39 (by decide +kernel)

private theorem row34_41 : Good 34 1 7 679190873714 4584179090552 :=
  .step 951974 (.zero _ _) row34_40 (by decide +kernel)

private theorem row34_42 : Good 34 1 8 643750670222 4973829997240 :=
  .step 956022 (.zero _ _) row34_41 (by decide +kernel)

private theorem row34_43 : Good 34 1 9 610279697273 5312739036785 :=
  .step 959637 (.zero _ _) row34_42 (by decide +kernel)

private theorem row34_44 : Good 34 1 10 578649493592 5605115035831 :=
  .step 962853 (.zero _ _) row34_43 (by decide +kernel)

private theorem row34_45 : Good 34 1 11 548743938503 5854852840272 :=
  .step 965749 (.zero _ _) row34_44 (by decide +kernel)

private theorem row34_46 : Good 34 1 12 520458499445 6065575034547 :=
  .step 968433 (.zero _ _) row34_45 (by decide +kernel)

private theorem row34_47 : Good 34 1 13 493694357623 6240604555350 :=
  .step 970848 (.zero _ _) row34_46 (by decide +kernel)

private theorem row34_48 : Good 34 1 14 468361784517 6383034002199 :=
  .step 973080 (.zero _ _) row34_47 (by decide +kernel)

private theorem row34_49 : Good 34 1 15 444378489368 6495740533249 :=
  .step 975193 (.zero _ _) row34_48 (by decide +kernel)

private theorem row34_50 : Good 34 1 16 421666104264 6581362065721 :=
  .step 977130 (.zero _ _) row34_49 (by decide +kernel)

private theorem row34_51 : Good 34 1 17 400153228879 6642364906902 :=
  .step 978981 (.zero _ _) row34_50 (by decide +kernel)

private theorem row34_52 : Good 34 1 18 379771717524 6681008390527 :=
  .step 980692 (.zero _ _) row34_51 (by decide +kernel)

private theorem row34_53 : Good 34 1 19 360459124270 6699404883338 :=
  .step 982340 (.zero _ _) row34_52 (by decide +kernel)

private theorem row34_54 : Good 34 1 20 342156260531 6699497034550 :=
  .step 983902 (.zero _ _) row34_53 (by decide +kernel)

private theorem row34_55 : Good 34 1 21 324807590716 6683080348204 :=
  .step 985386 (.zero _ _) row34_54 (by decide +kernel)

private theorem row34_56 : Good 34 1 22 308360559162 6651804891259 :=
  .step 986774 (.zero _ _) row34_55 (by decide +kernel)

private theorem row34_57 : Good 34 1 23 292766611987 6607212170837 :=
  .step 988125 (.zero _ _) row34_56 (by decide +kernel)

private theorem row34_58 : Good 34 1 24 277979629329 6550716213832 :=
  .step 989418 (.zero _ _) row34_57 (by decide +kernel)

private theorem row34_59 : Good 34 1 25 263956177810 6483620907458 :=
  .step 990657 (.zero _ _) row34_58 (by decide +kernel)

private theorem row34_60 : Good 34 1 26 250655362082 6407128580540 :=
  .step 991848 (.zero _ _) row34_59 (by decide +kernel)

private theorem row34_61 : Good 34 1 27 238038608666 6322345995396 :=
  .step 992993 (.zero _ _) row34_60 (by decide +kernel)

private theorem row34_62 : Good 34 1 28 226069546154 6230291850186 :=
  .step 994096 (.zero _ _) row34_61 (by decide +kernel)

private theorem row34_63 : Good 34 1 1 943381918064 896832202996 :=
  .step 876958 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_64 : Good 34 1 2 891803987036 1701190255206 :=
  .step 910022 (.zero _ _) row34_63 (by decide +kernel)

private theorem row34_65 : Good 34 1 3 843773500845 2420890400095 :=
  .step 924603 (.zero _ _) row34_64 (by decide +kernel)

private theorem row34_66 : Good 34 1 4 798769304792 3062894446025 :=
  .step 934146 (.zero _ _) row34_65 (by decide +kernel)

private theorem row34_67 : Good 34 1 5 756470946463 3633530011891 :=
  .step 941272 (.zero _ _) row34_66 (by decide +kernel)

private theorem row34_68 : Good 34 1 6 716644761324 4138620838080 :=
  .step 947069 (.zero _ _) row34_67 (by decide +kernel)

private theorem row34_69 : Good 34 1 7 679096431278 4583503769941 :=
  .step 951891 (.zero _ _) row34_68 (by decide +kernel)

private theorem row34_70 : Good 34 1 8 643658591028 4973081562400 :=
  .step 955949 (.zero _ _) row34_69 (by decide +kernel)

private theorem row34_71 : Good 34 1 9 610190289606 5311924716350 :=
  .step 959573 (.zero _ _) row34_70 (by decide +kernel)

private theorem row34_72 : Good 34 1 10 578562913421 5604241466324 :=
  .step 962795 (.zero _ _) row34_71 (by decide +kernel)

private theorem row34_73 : Good 34 1 11 548660306066 5853926754888 :=
  .step 965697 (.zero _ _) row34_72 (by decide +kernel)

private theorem row34_74 : Good 34 1 12 520377848357 6064602481153 :=
  .step 968385 (.zero _ _) row34_73 (by decide +kernel)

private theorem row34_75 : Good 34 1 13 493616703472 6239591500815 :=
  .step 970804 (.zero _ _) row34_74 (by decide +kernel)

private theorem row34_76 : Good 34 1 14 468287127190 6381986261024 :=
  .step 973040 (.zero _ _) row34_75 (by decide +kernel)

private theorem row34_77 : Good 34 1 15 444306768417 6494663017178 :=
  .step 975155 (.zero _ _) row34_76 (by decide +kernel)

private theorem row34_78 : Good 34 1 16 421597255089 6580259477174 :=
  .step 977094 (.zero _ _) row34_77 (by decide +kernel)

private theorem row34_79 : Good 34 1 17 400087204223 6641242053658 :=
  .step 978948 (.zero _ _) row34_78 (by decide +kernel)

private theorem row34_80 : Good 34 1 18 379708444417 6679869505889 :=
  .step 980661 (.zero _ _) row34_79 (by decide +kernel)

private theorem row34_81 : Good 34 1 19 360398509077 6698253592900 :=
  .step 982310 (.zero _ _) row34_80 (by decide +kernel)

private theorem row34_82 : Good 34 1 20 342098228819 6698337081681 :=
  .step 983874 (.zero _ _) row34_81 (by decide +kernel)

private theorem row34_83 : Good 34 1 21 324752050247 6681914892671 :=
  .step 985359 (.zero _ _) row34_82 (by decide +kernel)

private theorem row34_84 : Good 34 1 22 308307419702 6650636879501 :=
  .step 986748 (.zero _ _) row34_83 (by decide +kernel)

private theorem row34_85 : Good 34 1 23 292715800271 6606044669729 :=
  .step 988101 (.zero _ _) row34_84 (by decide +kernel)

private theorem row34_86 : Good 34 1 24 277931043483 6549551393758 :=
  .step 989394 (.zero _ _) row34_85 (by decide +kernel)

private theorem row34_87 : Good 34 1 25 263909747342 6482461424579 :=
  .step 990635 (.zero _ _) row34_86 (by decide +kernel)

private theorem row34_88 : Good 34 1 26 250610991143 6405976227657 :=
  .step 991826 (.zero _ _) row34_87 (by decide +kernel)

private theorem row34_89 : Good 34 1 1 943303972350 896729003195 :=
  .step 875680 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_90 : Good 34 1 2 891710419085 1700976576803 :=
  .step 909651 (.zero _ _) row34_89 (by decide +kernel)

private theorem row34_91 : Good 34 1 3 843674207246 2420567984283 :=
  .step 924384 (.zero _ _) row34_90 (by decide +kernel)

private theorem row34_92 : Good 34 1 4 798668192182 3062468381519 :=
  .step 933990 (.zero _ _) row34_91 (by decide +kernel)

private theorem row34_93 : Good 34 1 5 756369996179 3633006756907 :=
  .step 941150 (.zero _ _) row34_92 (by decide +kernel)

private theorem row34_94 : Good 34 1 6 716545181967 4138007813560 :=
  .step 946970 (.zero _ _) row34_93 (by decide +kernel)

private theorem row34_95 : Good 34 1 7 678998929657 4582808411736 :=
  .step 951807 (.zero _ _) row34_94 (by decide +kernel)

private theorem row34_96 : Good 34 1 8 643563612642 4972311354978 :=
  .step 955876 (.zero _ _) row34_95 (by decide +kernel)

private theorem row34_97 : Good 34 1 9 610098133842 5311087107905 :=
  .step 959509 (.zero _ _) row34_96 (by decide +kernel)

private theorem row34_98 : Good 34 1 10 578473759069 5603343610779 :=
  .step 962738 (.zero _ _) row34_97 (by decide +kernel)

private theorem row34_99 : Good 34 1 11 548574232801 5852975271722 :=
  .step 965645 (.zero _ _) row34_98 (by decide +kernel)

private theorem row34_100 : Good 34 1 12 520294910245 6063603922213 :=
  .step 968338 (.zero _ _) row34_99 (by decide +kernel)

private theorem row34_101 : Good 34 1 13 493536880173 6238551664094 :=
  .step 970760 (.zero _ _) row34_100 (by decide +kernel)

private theorem row34_102 : Good 34 1 14 468210387568 6380910755708 :=
  .step 972999 (.zero _ _) row34_101 (by decide +kernel)

private theorem row34_103 : Good 34 1 15 444233072024 6493557225050 :=
  .step 975117 (.zero _ _) row34_102 (by decide +kernel)

private theorem row34_104 : Good 34 1 16 421526553697 6579128572627 :=
  .step 977059 (.zero _ _) row34_103 (by decide +kernel)

private theorem row34_105 : Good 34 1 17 400019401185 6640090248542 :=
  .step 978914 (.zero _ _) row34_104 (by decide +kernel)

private theorem row34_106 : Good 34 1 18 379643463959 6678701129224 :=
  .step 980629 (.zero _ _) row34_105 (by decide +kernel)

private theorem row34_107 : Good 34 1 19 360336292173 6697073067783 :=
  .step 982281 (.zero _ _) row34_106 (by decide +kernel)

private theorem row34_108 : Good 34 1 20 342038659216 6697147526551 :=
  .step 983845 (.zero _ _) row34_107 (by decide +kernel)

private theorem row34_109 : Good 34 1 21 324695049998 6680719894377 :=
  .step 985332 (.zero _ _) row34_108 (by decide +kernel)

private theorem row34_110 : Good 34 1 22 308252910324 6649439798499 :=
  .step 986723 (.zero _ _) row34_109 (by decide +kernel)

private theorem row34_111 : Good 34 1 23 292663673045 6604847938751 :=
  .step 988076 (.zero _ _) row34_110 (by decide +kernel)

private theorem row34_112 : Good 34 1 24 277881222862 6548357923398 :=
  .step 989371 (.zero _ _) row34_111 (by decide +kernel)

private theorem row34_113 : Good 34 1 1 943221830661 896621769192 :=
  .step 874337 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_114 : Good 34 1 2 891612604430 1700755021320 :=
  .step 909275 (.zero _ _) row34_113 (by decide +kernel)

private theorem row34_115 : Good 34 1 3 843570794829 2420234126444 :=
  .step 924163 (.zero _ _) row34_114 (by decide +kernel)

private theorem row34_116 : Good 34 1 4 798563134307 3062027660518 :=
  .step 933833 (.zero _ _) row34_115 (by decide +kernel)

private theorem row34_117 : Good 34 1 5 756265309641 3632466100192 :=
  .step 941028 (.zero _ _) row34_116 (by decide +kernel)

private theorem row34_118 : Good 34 1 6 716442023527 4137374695856 :=
  .step 946870 (.zero _ _) row34_117 (by decide +kernel)

private theorem row34_119 : Good 34 1 7 678898036858 4582090770535 :=
  .step 951723 (.zero _ _) row34_118 (by decide +kernel)

private theorem row34_120 : Good 34 1 8 643465420434 4971516939525 :=
  .step 955803 (.zero _ _) row34_119 (by decide +kernel)

private theorem row34_121 : Good 34 1 9 610002898681 5310223311373 :=
  .step 959444 (.zero _ _) row34_120 (by decide +kernel)

private theorem row34_122 : Good 34 1 10 578381654143 5602417784435 :=
  .step 962680 (.zero _ _) row34_121 (by decide +kernel)

private theorem row34_123 : Good 34 1 11 548485361791 5851994545709 :=
  .step 965593 (.zero _ _) row34_122 (by decide +kernel)

private theorem row34_124 : Good 34 1 12 520209291213 6062574710299 :=
  .step 968290 (.zero _ _) row34_123 (by decide +kernel)

private theorem row34_125 : Good 34 1 13 493454540248 6237480608204 :=
  .step 970717 (.zero _ _) row34_124 (by decide +kernel)

private theorem row34_126 : Good 34 1 14 468131260716 6379803298123 :=
  .step 972958 (.zero _ _) row34_125 (by decide +kernel)

private theorem row34_127 : Good 34 1 15 444157134209 6492419246634 :=
  .step 975080 (.zero _ _) row34_126 (by decide +kernel)

private theorem row34_128 : Good 34 1 16 421453703609 6577964686601 :=
  .step 977023 (.zero _ _) row34_127 (by decide +kernel)

private theorem row34_129 : Good 34 1 17 399949580123 6638905493774 :=
  .step 978881 (.zero _ _) row34_128 (by decide +kernel)

private theorem row34_130 : Good 34 1 18 379576588166 6677499949614 :=
  .step 980598 (.zero _ _) row34_129 (by decide +kernel)

private theorem row34_131 : Good 34 1 19 360272257826 6695859280374 :=
  .step 982251 (.zero _ _) row34_130 (by decide +kernel)

private theorem row34_132 : Good 34 1 20 341977382262 6695925047747 :=
  .step 983817 (.zero _ _) row34_131 (by decide +kernel)

private theorem row34_133 : Good 34 1 21 324636429107 6679492040338 :=
  .step 985305 (.zero _ _) row34_132 (by decide +kernel)

private theorem row34_134 : Good 34 1 22 308196846674 6648209656397 :=
  .step 986697 (.zero _ _) row34_133 (by decide +kernel)

private theorem row34_135 : Good 34 1 1 943135027356 896510057663 :=
  .step 872922 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_136 : Good 34 1 2 891510048923 1700524637802 :=
  .step 908893 (.zero _ _) row34_135 (by decide +kernel)

private theorem row34_137 : Good 34 1 3 843462796131 2419887481477 :=
  .step 923940 (.zero _ _) row34_136 (by decide +kernel)

private theorem row34_138 : Good 34 1 4 798453688728 3061570584648 :=
  .step 933675 (.zero _ _) row34_137 (by decide +kernel)

private theorem row34_139 : Good 34 1 5 756156467923 3631906027425 :=
  .step 940906 (.zero _ _) row34_138 (by decide +kernel)

private theorem row34_140 : Good 34 1 6 716334929037 4136719436856 :=
  .step 946770 (.zero _ _) row34_139 (by decide +kernel)

private theorem row34_141 : Good 34 1 7 678793377285 4581348311017 :=
  .step 951638 (.zero _ _) row34_140 (by decide +kernel)

private theorem row34_142 : Good 34 1 8 643363658450 4970695565485 :=
  .step 955730 (.zero _ _) row34_141 (by decide +kernel)

private theorem row34_143 : Good 34 1 9 609904279777 5309330689706 :=
  .step 959379 (.zero _ _) row34_142 (by decide +kernel)

private theorem row34_144 : Good 34 1 10 578286341247 5601461517829 :=
  .step 962622 (.zero _ _) row34_143 (by decide +kernel)

private theorem row34_145 : Good 34 1 11 548393448968 5850981995337 :=
  .step 965541 (.zero _ _) row34_144 (by decide +kernel)

private theorem row34_146 : Good 34 1 12 520120787495 6061512503213 :=
  .step 968242 (.zero _ _) row34_145 (by decide +kernel)

private theorem row34_147 : Good 34 1 13 493369438138 6236375240744 :=
  .step 970673 (.zero _ _) row34_146 (by decide +kernel)

private theorem row34_148 : Good 34 1 14 468049513693 6378660724656 :=
  .step 972917 (.zero _ _) row34_147 (by decide +kernel)

private theorem row34_149 : Good 34 1 15 444078687317 6491245162482 :=
  .step 975042 (.zero _ _) row34_148 (by decide +kernel)

private theorem row34_150 : Good 34 1 16 421378494966 6576764553015 :=
  .step 976988 (.zero _ _) row34_149 (by decide +kernel)

private theorem row34_151 : Good 34 1 17 399877521047 6637684138152 :=
  .step 978848 (.zero _ _) row34_150 (by decide +kernel)

private theorem row34_152 : Good 34 1 18 379507568825 6676261586712 :=
  .step 980566 (.zero _ _) row34_151 (by decide +kernel)

private theorem row34_153 : Good 34 1 19 360206189115 6694608193319 :=
  .step 982221 (.zero _ _) row34_152 (by decide +kernel)

private theorem row34_154 : Good 34 1 20 341914174401 6694665255515 :=
  .step 983789 (.zero _ _) row34_153 (by decide +kernel)

private theorem row34_155 : Good 34 1 1 943043089269 896393440952 :=
  .step 871428 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_156 : Good 34 1 2 891402358648 1700284725811 :=
  .step 908506 (.zero _ _) row34_155 (by decide +kernel)

private theorem row34_157 : Good 34 1 3 843349887760 2419527189526 :=
  .step 923716 (.zero _ _) row34_156 (by decide +kernel)

private theorem row34_158 : Good 34 1 4 798339549403 3061096046846 :=
  .step 933516 (.zero _ _) row34_157 (by decide +kernel)

private theorem row34_159 : Good 34 1 5 756043138708 3631324992048 :=
  .step 940783 (.zero _ _) row34_158 (by decide +kernel)

private theorem row34_160 : Good 34 1 6 716223583749 4136040265818 :=
  .step 946670 (.zero _ _) row34_159 (by decide +kernel)

private theorem row34_161 : Good 34 1 7 678684727503 4580579595889 :=
  .step 951554 (.zero _ _) row34_160 (by decide +kernel)

private theorem row34_162 : Good 34 1 8 643258079826 4969845381706 :=
  .step 955656 (.zero _ _) row34_161 (by decide +kernel)

private theorem row34_163 : Good 34 1 9 609802076202 5308407557402 :=
  .step 959315 (.zero _ _) row34_162 (by decide +kernel)

private theorem row34_164 : Good 34 1 10 578187629900 5600473026272 :=
  .step 962564 (.zero _ _) row34_163 (by decide +kernel)

private theorem row34_165 : Good 34 1 11 548298284366 5849935428546 :=
  .step 965488 (.zero _ _) row34_164 (by decide +kernel)

private theorem row34_166 : Good 34 1 12 520029227666 6060415357903 :=
  .step 968195 (.zero _ _) row34_165 (by decide +kernel)

private theorem row34_167 : Good 34 1 13 493281411262 6235233560047 :=
  .step 970628 (.zero _ _) row34_166 (by decide +kernel)

private theorem row34_168 : Good 34 1 14 467965016964 6377481328532 :=
  .step 972877 (.zero _ _) row34_167 (by decide +kernel)

private theorem row34_169 : Good 34 1 15 443997631794 6490033581881 :=
  .step 975004 (.zero _ _) row34_168 (by decide +kernel)

private theorem row34_170 : Good 34 1 16 421300789217 6575526055449 :=
  .step 976952 (.zero _ _) row34_169 (by decide +kernel)

private theorem row34_171 : Good 34 1 17 399803071643 6636423690328 :=
  .step 978814 (.zero _ _) row34_170 (by decide +kernel)

private theorem row34_172 : Good 34 1 18 379436300826 6674984240038 :=
  .step 980535 (.zero _ _) row34_171 (by decide +kernel)

private theorem row34_173 : Good 34 1 19 360137986285 6693317998793 :=
  .step 982191 (.zero _ _) row34_172 (by decide +kernel)

private theorem row34_174 : Good 34 1 1 942840880271 896142633276 :=
  .step 868159 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_175 : Good 34 1 2 891168751020 1699770885585 :=
  .step 907716 (.zero _ _) row34_174 (by decide +kernel)

private theorem row34_176 : Good 34 1 3 843106475021 2418757345201 :=
  .step 923261 (.zero _ _) row34_175 (by decide +kernel)

private theorem row34_177 : Good 34 1 4 798094521664 3060084286512 :=
  .step 933196 (.zero _ _) row34_176 (by decide +kernel)

private theorem row34_178 : Good 34 1 5 755800534215 3630088058133 :=
  .step 940535 (.zero _ _) row34_177 (by decide +kernel)

private theorem row34_179 : Good 34 1 6 715985748473 4134596316190 :=
  .step 946469 (.zero _ _) row34_178 (by decide +kernel)

private theorem row34_180 : Good 34 1 7 678449788544 4578924127233 :=
  .step 951298 (.zero _ _) row34_179 (by decide +kernel)

private theorem row34_181 : Good 34 1 8 643030240563 4968017246036 :=
  .step 955509 (.zero _ _) row34_180 (by decide +kernel)

private theorem row34_182 : Good 34 1 9 609581789948 5306424223235 :=
  .step 959185 (.zero _ _) row34_181 (by decide +kernel)

private theorem row34_183 : Good 34 1 10 577975152628 5598351423417 :=
  .step 962448 (.zero _ _) row34_182 (by decide +kernel)

private theorem row34_184 : Good 34 1 11 548093709371 5847691541196 :=
  .step 965383 (.zero _ _) row34_183 (by decide +kernel)

private theorem row34_185 : Good 34 1 12 519831213341 6058048342538 :=
  .step 968051 (.zero _ _) row34_184 (by decide +kernel)

private theorem row34_186 : Good 34 1 13 493091282221 6232773179121 :=
  .step 970540 (.zero _ _) row34_185 (by decide +kernel)

private theorem row34_187 : Good 34 1 14 467782622116 6374940792504 :=
  .step 972795 (.zero _ _) row34_186 (by decide +kernel)

private theorem row34_188 : Good 34 1 15 443822806538 6487425470449 :=
  .step 974928 (.zero _ _) row34_187 (by decide +kernel)

private theorem row34_189 : Good 34 1 16 421133336240 6572862023767 :=
  .step 976881 (.zero _ _) row34_188 (by decide +kernel)

private theorem row34_190 : Good 34 1 17 399642767319 6633714375941 :=
  .step 978747 (.zero _ _) row34_189 (by decide +kernel)

private theorem row34_191 : Good 34 1 1 942728924373 896006847148 :=
  .step 866359 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_192 : Good 34 1 2 891041186783 1699493829750 :=
  .step 907312 (.zero _ _) row34_191 (by decide +kernel)

private theorem row34_193 : Good 34 1 3 842974462098 2418343500444 :=
  .step 923031 (.zero _ _) row34_192 (by decide +kernel)

private theorem row34_194 : Good 34 1 4 797962159852 3059541438500 :=
  .step 933034 (.zero _ _) row34_193 (by decide +kernel)

private theorem row34_195 : Good 34 1 5 755669863835 3629425484022 :=
  .step 940410 (.zero _ _) row34_194 (by decide +kernel)

private theorem row34_196 : Good 34 1 6 715857897196 4133823690928 :=
  .step 946367 (.zero _ _) row34_195 (by decide +kernel)

private theorem row34_197 : Good 34 1 7 678325462174 4578051602179 :=
  .step 951213 (.zero _ _) row34_196 (by decide +kernel)

private theorem row34_198 : Good 34 1 8 642909805252 4967054318259 :=
  .step 955435 (.zero _ _) row34_197 (by decide +kernel)

private theorem row34_199 : Good 34 1 9 609465437761 5305379963269 :=
  .step 959119 (.zero _ _) row34_198 (by decide +kernel)

private theorem row34_200 : Good 34 1 10 577863027557 5597235039584 :=
  .step 962390 (.zero _ _) row34_199 (by decide +kernel)

private theorem row34_201 : Good 34 1 11 547985825720 5846511293171 :=
  .step 965330 (.zero _ _) row34_200 (by decide +kernel)

private theorem row34_202 : Good 34 1 12 519727536120 6056811984013 :=
  .step 968002 (.zero _ _) row34_201 (by decide +kernel)

private theorem row34_203 : Good 34 1 13 492991788387 6231488527970 :=
  .step 970496 (.zero _ _) row34_202 (by decide +kernel)

private theorem row34_204 : Good 34 1 14 467687223193 6373614745145 :=
  .step 972754 (.zero _ _) row34_203 (by decide +kernel)

private theorem row34_205 : Good 34 1 15 443731384726 6486064234962 :=
  .step 974889 (.zero _ _) row34_204 (by decide +kernel)

private theorem row34_206 : Good 34 1 16 421045794898 6571471838180 :=
  .step 976845 (.zero _ _) row34_205 (by decide +kernel)

private theorem row34_207 : Good 34 1 1 942608206773 895862671091 :=
  .step 864426 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_208 : Good 34 1 2 890905004988 1699200596962 :=
  .step 906902 (.zero _ _) row34_207 (by decide +kernel)

private theorem row34_209 : Good 34 1 3 842834195935 2417906409554 :=
  .step 922799 (.zero _ _) row34_208 (by decide +kernel)

private theorem row34_210 : Good 34 1 4 797821985456 3058969181935 :=
  .step 932872 (.zero _ _) row34_209 (by decide +kernel)

private theorem row34_211 : Good 34 1 5 755531795420 3628727995524 :=
  .step 940285 (.zero _ _) row34_210 (by decide +kernel)

private theorem row34_212 : Good 34 1 6 715723078114 4133011501536 :=
  .step 946266 (.zero _ _) row34_211 (by decide +kernel)

private theorem row34_213 : Good 34 1 7 678194496560 4577134957167 :=
  .step 951127 (.zero _ _) row34_212 (by decide +kernel)

private theorem row34_214 : Good 34 1 8 642783042800 4966043201734 :=
  .step 955360 (.zero _ _) row34_213 (by decide +kernel)

private theorem row34_215 : Good 34 1 9 609343121180 5304284491694 :=
  .step 959054 (.zero _ _) row34_214 (by decide +kernel)

private theorem row34_216 : Good 34 1 10 577745216731 5596064281748 :=
  .step 962331 (.zero _ _) row34_215 (by decide +kernel)

private theorem row34_217 : Good 34 1 11 547872550742 5845274217424 :=
  .step 965277 (.zero _ _) row34_216 (by decide +kernel)

private theorem row34_218 : Good 34 1 12 519618773692 6055517053730 :=
  .step 967954 (.zero _ _) row34_217 (by decide +kernel)

private theorem row34_219 : Good 34 1 13 492887471310 6230143587394 :=
  .step 970452 (.zero _ _) row34_218 (by decide +kernel)

private theorem row34_220 : Good 34 1 14 467587248934 6372227007417 :=
  .step 972713 (.zero _ _) row34_219 (by decide +kernel)

private theorem row34_221 : Good 34 1 15 443634759708 6484627379737 :=
  .step 974813 (.zero _ _) row34_220 (by decide +kernel)

private theorem row34_222 : Good 34 1 1 942477361965 895708824354 :=
  .step 862340 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_223 : Good 34 1 2 890758914955 1698888754116 :=
  .step 906486 (.zero _ _) row34_222 (by decide +kernel)

private theorem row34_224 : Good 34 1 3 842684455745 2417442601398 :=
  .step 922565 (.zero _ _) row34_223 (by decide +kernel)

private theorem row34_225 : Good 34 1 4 797672751751 3058362745235 :=
  .step 932708 (.zero _ _) row34_224 (by decide +kernel)

private theorem row34_226 : Good 34 1 5 755385105898 3627989716923 :=
  .step 940159 (.zero _ _) row34_225 (by decide +kernel)

private theorem row34_227 : Good 34 1 6 715580053017 4132152576064 :=
  .step 946164 (.zero _ _) row34_226 (by decide +kernel)

private theorem row34_228 : Good 34 1 7 678055755907 4576166515922 :=
  .step 951041 (.zero _ _) row34_227 (by decide +kernel)

private theorem row34_229 : Good 34 1 8 642648947063 4964976130068 :=
  .step 955286 (.zero _ _) row34_228 (by decide +kernel)

private theorem row34_230 : Good 34 1 9 609213820364 5303128920903 :=
  .step 958988 (.zero _ _) row34_229 (by decide +kernel)

private theorem row34_231 : Good 34 1 10 577620815516 5594830393571 :=
  .step 962273 (.zero _ _) row34_230 (by decide +kernel)

private theorem row34_232 : Good 34 1 11 547753026625 5843971167567 :=
  .step 965224 (.zero _ _) row34_231 (by decide +kernel)

private theorem row34_233 : Good 34 1 12 519504084832 6054153746053 :=
  .step 967906 (.zero _ _) row34_232 (by decide +kernel)

private theorem row34_234 : Good 34 1 13 492777506952 6228727933341 :=
  .step 970407 (.zero _ _) row34_233 (by decide +kernel)

private theorem row34_235 : Good 34 1 14 467481917632 6370766918532 :=
  .step 972672 (.zero _ _) row34_234 (by decide +kernel)

private theorem row34_236 : Good 34 1 1 942177179530 895364348668 :=
  .step 857590 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_237 : Good 34 1 2 890429236479 1698194382378 :=
  .step 905634 (.zero _ _) row34_236 (by decide +kernel)

private theorem row34_238 : Good 34 1 3 842349200508 2416413727423 :=
  .step 922091 (.zero _ _) row34_237 (by decide +kernel)

private theorem row34_239 : Good 34 1 4 797340375836 3057021573159 :=
  .step 932379 (.zero _ _) row34_238 (by decide +kernel)

private theorem row34_240 : Good 34 1 5 755059575764 3626360658466 :=
  .step 939906 (.zero _ _) row34_239 (by decide +kernel)

private theorem row34_241 : Good 34 1 6 715263468825 4130260435025 :=
  .step 945958 (.zero _ _) row34_240 (by decide +kernel)

private theorem row34_242 : Good 34 1 7 677749306868 4574036231815 :=
  .step 950868 (.zero _ _) row34_241 (by decide +kernel)

private theorem row34_243 : Good 34 1 8 642353267642 4962631753053 :=
  .step 955137 (.zero _ _) row34_242 (by decide +kernel)

private theorem row34_244 : Good 34 1 9 608929196009 5300593409212 :=
  .step 958857 (.zero _ _) row34_243 (by decide +kernel)

private theorem row34_245 : Good 34 1 10 577347279458 5592125182271 :=
  .step 962155 (.zero _ _) row34_244 (by decide +kernel)

private theorem row34_246 : Good 34 1 11 547490525353 5841116962413 :=
  .step 965118 (.zero _ _) row34_245 (by decide +kernel)

private theorem row34_247 : Good 34 1 12 519252437410 6051169683486 :=
  .step 967809 (.zero _ _) row34_246 (by decide +kernel)

private theorem row34_248 : Good 34 1 13 492536481691 6225632009264 :=
  .step 970318 (.zero _ _) row34_247 (by decide +kernel)

private theorem row34_249 : Good 34 1 1 942002272930 895168418935 :=
  .step 854845 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_250 : Good 34 1 2 890240439380 1697801948644 :=
  .step 905199 (.zero _ _) row34_249 (by decide +kernel)

private theorem row34_251 : Good 34 1 3 842158758927 2415834564178 :=
  .step 921851 (.zero _ _) row34_250 (by decide +kernel)

private theorem row34_252 : Good 34 1 4 797152479600 3056268629165 :=
  .step 932212 (.zero _ _) row34_251 (by decide +kernel)

private theorem row34_253 : Good 34 1 5 754876191106 3625448066152 :=
  .step 939778 (.zero _ _) row34_252 (by decide +kernel)

private theorem row34_254 : Good 34 1 6 715085645408 4129202615411 :=
  .step 945855 (.zero _ _) row34_253 (by decide +kernel)

private theorem row34_255 : Good 34 1 7 677577558116 4572847141224 :=
  .step 950781 (.zero _ _) row34_254 (by decide +kernel)

private theorem row34_256 : Good 34 1 8 642187854849 4961324885332 :=
  .step 955062 (.zero _ _) row34_255 (by decide +kernel)

private theorem row34_257 : Good 34 1 9 608770209756 5299181597510 :=
  .step 958791 (.zero _ _) row34_256 (by decide +kernel)

private theorem row34_258 : Good 34 1 10 577194703166 5590620544675 :=
  .step 962096 (.zero _ _) row34_257 (by decide +kernel)

private theorem row34_259 : Good 34 1 11 547344284862 5839531008920 :=
  .step 965065 (.zero _ _) row34_258 (by decide +kernel)

private theorem row34_260 : Good 34 1 12 519112383958 6049512879948 :=
  .step 967760 (.zero _ _) row34_259 (by decide +kernel)

private theorem row34_261 : Good 34 1 1 941580353098 894707782051 :=
  .step 848291 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_262 : Good 34 1 2 889793367649 1696885447492 :=
  .step 904305 (.zero _ _) row34_261 (by decide +kernel)

private theorem row34_263 : Good 34 1 3 841711853926 2414488285736 :=
  .step 921365 (.zero _ _) row34_262 (by decide +kernel)

private theorem row34_264 : Good 34 1 4 796714151683 3054524767600 :=
  .step 931877 (.zero _ _) row34_263 (by decide +kernel)

private theorem row34_265 : Good 34 1 5 754450207206 3623340491936 :=
  .step 939522 (.zero _ _) row34_264 (by decide +kernel)

private theorem row34_266 : Good 34 1 6 714673869514 4126764986604 :=
  .step 945648 (.zero _ _) row34_265 (by decide +kernel)

private theorem row34_267 : Good 34 1 7 677180841965 4570111990345 :=
  .step 950606 (.zero _ _) row34_266 (by decide +kernel)

private theorem row34_268 : Good 34 1 8 641806558346 4958323454434 :=
  .step 954911 (.zero _ _) row34_267 (by decide +kernel)

private theorem row34_269 : Good 34 1 9 608404395557 5295943760807 :=
  .step 958659 (.zero _ _) row34_268 (by decide +kernel)

private theorem row34_270 : Good 34 1 10 576844192853 5587174167802 :=
  .step 961978 (.zero _ _) row34_269 (by decide +kernel)

private theorem row34_271 : Good 34 1 11 547008764793 5835902122193 :=
  .step 964958 (.zero _ _) row34_270 (by decide +kernel)

private theorem row34_272 : Good 34 1 1 941003103000 894099109841 :=
  .step 839476 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_273 : Good 34 1 2 889197898350 1695687141045 :=
  .step 903382 (.zero _ _) row34_272 (by decide +kernel)

private theorem row34_274 : Good 34 1 3 841124130008 2412740038168 :=
  .step 920870 (.zero _ _) row34_273 (by decide +kernel)

private theorem row34_275 : Good 34 1 4 796142358573 3052271638012 :=
  .step 931538 (.zero _ _) row34_274 (by decide +kernel)

private theorem row34_276 : Good 34 1 5 753897718580 3620628057432 :=
  .step 939263 (.zero _ _) row34_275 (by decide +kernel)

private theorem row34_277 : Good 34 1 6 714142186125 4123637828680 :=
  .step 945439 (.zero _ _) row34_276 (by decide +kernel)

private theorem row34_278 : Good 34 1 7 676670477869 4566612813372 :=
  .step 950430 (.zero _ _) row34_277 (by decide +kernel)

private theorem row34_279 : Good 34 1 8 641317556103 4954492937821 :=
  .step 954760 (.zero _ _) row34_278 (by decide +kernel)

private theorem row34_280 : Good 34 1 9 607936452813 5291819942398 :=
  .step 958526 (.zero _ _) row34_279 (by decide +kernel)

private theorem row34_281 : Good 34 1 10 576396824870 5582792644372 :=
  .step 961859 (.zero _ _) row34_280 (by decide +kernel)

private theorem row34_282 : Good 34 1 1 940089852041 893170541203 :=
  .step 825877 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_283 : Good 34 1 2 888283172999 1693881128110 :=
  .step 902427 (.zero _ _) row34_282 (by decide +kernel)

private theorem row34_284 : Good 34 1 3 840234031963 2410126370197 :=
  .step 920367 (.zero _ _) row34_283 (by decide +kernel)

private theorem row34_285 : Good 34 1 4 795284149856 3048922833493 :=
  .step 931194 (.zero _ _) row34_284 (by decide +kernel)

private theorem row34_286 : Good 34 1 5 753073898390 3616615215456 :=
  .step 939001 (.zero _ _) row34_285 (by decide +kernel)

private theorem row34_287 : Good 34 1 6 713353451292 4119029237690 :=
  .step 945229 (.zero _ _) row34_286 (by decide +kernel)

private theorem row34_288 : Good 34 1 7 675916522579 4561472671358 :=
  .step 950253 (.zero _ _) row34_287 (by decide +kernel)

private theorem row34_289 : Good 34 1 8 640597662435 4948881665310 :=
  .step 954608 (.zero _ _) row34_288 (by decide +kernel)

private theorem row34_290 : Good 34 1 9 607249610870 5285793707654 :=
  .step 958392 (.zero _ _) row34_289 (by decide +kernel)

private theorem row34_291 : Good 34 1 1 937809901036 890942272693 :=
  .step 793670 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_292 : Good 34 1 2 886075238630 1689609774692 :=
  .step 901437 (.zero _ _) row34_291 (by decide +kernel)

private theorem row34_293 : Good 34 1 3 838120245892 2404004245085 :=
  .step 919854 (.zero _ _) row34_292 (by decide +kernel)

private theorem row34_294 : Good 34 1 4 793267579361 3041135224067 :=
  .step 930846 (.zero _ _) row34_293 (by decide +kernel)

private theorem row34_295 : Good 34 1 5 751153189212 3607336973846 :=
  .step 938738 (.zero _ _) row34_294 (by decide +kernel)

private theorem row34_296 : Good 34 1 6 711521379156 4108398743446 :=
  .step 944910 (.zero _ _) row34_295 (by decide +kernel)

private theorem row34_297 : Good 34 1 7 674174006476 4549663784310 :=
  .step 950076 (.zero _ _) row34_296 (by decide +kernel)

private theorem row34_298 : Good 34 1 8 638940846598 4936034978070 :=
  .step 954455 (.zero _ _) row34_297 (by decide +kernel)

private theorem row34_299 : Good 34 2 1 943526869012 897028112194 :=
  .step 879344 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_300 : Good 34 2 2 891979994979 1701597081345 :=
  .step 910750 (.zero _ _) row34_299 (by decide +kernel)

private theorem row34_301 : Good 34 2 3 843961354985 2421505613158 :=
  .step 925037 (.zero _ _) row34_300 (by decide +kernel)

private theorem row34_302 : Good 34 2 4 798961276338 3063708731395 :=
  .step 934456 (.zero _ _) row34_301 (by decide +kernel)

private theorem row34_303 : Good 34 2 5 756663008679 3634530903322 :=
  .step 941513 (.zero _ _) row34_302 (by decide +kernel)

private theorem row34_304 : Good 34 2 6 716834560529 4139794594249 :=
  .step 947266 (.zero _ _) row34_303 (by decide +kernel)

private theorem row34_305 : Good 34 2 7 679282528980 4584836208685 :=
  .step 952058 (.zero _ _) row34_304 (by decide +kernel)

private theorem row34_306 : Good 34 2 8 677177648836 5246149394891 :=
  .step 956094 row34_298 row34_305 (by decide +kernel)

private theorem row34_307 : Good 34 2 9 673542061947 5888849513035 :=
  .step 959701 row34_290 row34_306 (by decide +kernel)

private theorem row34_308 : Good 34 2 10 668507401308 6509951846040 :=
  .step 962910 row34_281 row34_307 (by decide +kernel)

private theorem row34_309 : Good 34 2 11 662228793647 7107197181540 :=
  .step 965853 row34_271 row34_308 (by decide +kernel)

private theorem row34_310 : Good 34 2 12 654852084998 7678781124683 :=
  .step 968480 row34_260 row34_309 (by decide +kernel)

private theorem row34_311 : Good 34 2 13 646505500057 8223208209453 :=
  .step 970892 row34_248 row34_310 (by decide +kernel)

private theorem row34_312 : Good 34 2 14 637320120863 8739500453013 :=
  .step 973161 row34_235 row34_311 (by decide +kernel)

private theorem row34_313 : Good 34 2 15 627402485387 9226805095472 :=
  .step 975231 row34_221 row34_312 (by decide +kernel)

private theorem row34_314 : Good 34 2 16 616855860287 9684619707332 :=
  .step 977165 row34_206 row34_313 (by decide +kernel)

private theorem row34_315 : Good 34 2 17 605774275405 10112678566670 :=
  .step 979014 row34_190 row34_314 (by decide +kernel)

private theorem row34_316 : Good 34 2 18 594246619423 10510984311512 :=
  .step 980755 row34_172 row34_315 (by decide +kernel)

private theorem row34_317 : Good 34 2 19 582341799896 10879503017636 :=
  .step 982370 row34_173 row34_316 (by decide +kernel)

private theorem row34_318 : Good 34 2 20 570134048992 11218574103117 :=
  .step 983930 row34_154 row34_317 (by decide +kernel)

private theorem row34_319 : Good 34 2 21 557686664677 11528597109793 :=
  .step 985412 row34_133 row34_318 (by decide +kernel)

private theorem row34_320 : Good 34 2 22 545053744962 11810017208351 :=
  .step 986799 row34_134 row34_319 (by decide +kernel)

private theorem row34_321 : Good 34 2 23 532290547546 12063519129763 :=
  .step 988149 row34_111 row34_320 (by decide +kernel)

private theorem row34_322 : Good 34 2 24 519441188751 12289738870052 :=
  .step 989441 row34_112 row34_321 (by decide +kernel)

private theorem row34_323 : Good 34 2 25 506550482366 12489505044538 :=
  .step 990680 row34_87 row34_322 (by decide +kernel)

private theorem row34_324 : Good 34 2 26 493653888711 12663581879930 :=
  .step 991869 row34_88 row34_323 (by decide +kernel)

private theorem row34_325 : Good 34 2 27 480787735912 12812899070163 :=
  .step 993014 row34_61 row34_324 (by decide +kernel)

private theorem row34_326 : Good 34 2 28 467980235055 12938305090634 :=
  .step 994116 row34_62 row34_325 (by decide +kernel)

private theorem row34_327 : Good 34 2 29 455260606828 13040791678536 :=
  .step 995180 row34_30 row34_326 (by decide +kernel)

private theorem row34_328 : Good 34 2 30 442650943256 13121255037778 :=
  .step 996207 row34_31 row34_327 (by decide +kernel)

private theorem row34_329 : Good 34 2 31 430172719912 13180662317462 :=
  .step 997201 row34_32 row34_328 (by decide +kernel)

private theorem row34_330 : Good 34 2 32 417844851989 13219986472428 :=
  .step 998163 row34_33 row34_329 (by decide +kernel)

private theorem row34_331 : Good 34 2 33 405683926059 13240201212261 :=
  .step 999095 row34_34 row34_330 (by decide +kernel)

private theorem row34_332 : Good 34 1 27 237996217790 6321202725512 :=
  .step 992972 (.zero _ _) row34_88 (by decide +kernel)

private theorem row34_333 : Good 34 1 28 226029058119 6229159445669 :=
  .step 994076 (.zero _ _) row34_332 (by decide +kernel)

private theorem row34_334 : Good 34 1 25 263862131046 6481273239545 :=
  .step 990612 (.zero _ _) row34_112 (by decide +kernel)

private theorem row34_335 : Good 34 1 26 250565506950 6404795832870 :=
  .step 991805 (.zero _ _) row34_334 (by decide +kernel)

private theorem row34_336 : Good 34 1 23 292610070268 6603618357923 :=
  .step 988051 (.zero _ _) row34_134 (by decide +kernel)

private theorem row34_337 : Good 34 1 24 277829987140 6547131534496 :=
  .step 989347 (.zero _ _) row34_336 (by decide +kernel)

private theorem row34_338 : Good 34 1 21 324575524318 6678217518034 :=
  .step 985251 (.zero _ _) row34_154 (by decide +kernel)

private theorem row34_339 : Good 34 1 22 308138614914 6646933060513 :=
  .step 986671 (.zero _ _) row34_338 (by decide +kernel)

private theorem row34_340 : Good 34 1 20 341848923307 6693365988561 :=
  .step 983760 (.zero _ _) row34_173 (by decide +kernel)

private theorem row34_341 : Good 34 1 1 942945287497 896271198110 :=
  .step 869844 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_342 : Good 34 1 2 891288844387 1700033953968 :=
  .step 908114 (.zero _ _) row34_341 (by decide +kernel)

private theorem row34_343 : Good 34 1 3 843231319333 2419151053812 :=
  .step 923489 (.zero _ _) row34_342 (by decide +kernel)

private theorem row34_344 : Good 34 1 4 798220006105 3060601283946 :=
  .step 933356 (.zero _ _) row34_343 (by decide +kernel)

private theorem row34_345 : Good 34 1 5 755924649480 3630719727979 :=
  .step 940659 (.zero _ _) row34_344 (by decide +kernel)

private theorem row34_346 : Good 34 1 6 716107310793 4135333227654 :=
  .step 946569 (.zero _ _) row34_345 (by decide +kernel)

private theorem row34_347 : Good 34 1 7 678571371413 4579779722928 :=
  .step 951469 (.zero _ _) row34_346 (by decide +kernel)

private theorem row34_348 : Good 34 1 8 643148076162 4968961644380 :=
  .step 955583 (.zero _ _) row34_347 (by decide +kernel)

private theorem row34_349 : Good 34 1 9 609695645117 5307448255922 :=
  .step 959250 (.zero _ _) row34_348 (by decide +kernel)

private theorem row34_350 : Good 34 1 10 578084910626 5599446346726 :=
  .step 962506 (.zero _ _) row34_349 (by decide +kernel)

private theorem row34_351 : Good 34 1 11 548199348762 5848849267910 :=
  .step 965436 (.zero _ _) row34_350 (by decide +kernel)

private theorem row34_352 : Good 34 1 12 519934063911 6059276835627 :=
  .step 968147 (.zero _ _) row34_351 (by decide +kernel)

private theorem row34_353 : Good 34 1 13 493189992285 6234049624392 :=
  .step 970584 (.zero _ _) row34_352 (by decide +kernel)

private theorem row34_354 : Good 34 1 14 467877277823 6376258346242 :=
  .step 972836 (.zero _ _) row34_353 (by decide +kernel)

private theorem row34_355 : Good 34 1 15 443913500182 6488777625483 :=
  .step 974966 (.zero _ _) row34_354 (by decide +kernel)

private theorem row34_356 : Good 34 1 16 421220186910 6574242929683 :=
  .step 976917 (.zero _ _) row34_355 (by decide +kernel)

private theorem row34_357 : Good 34 1 17 399725894544 6635118536006 :=
  .step 978781 (.zero _ _) row34_356 (by decide +kernel)

private theorem row34_358 : Good 34 1 18 379362424571 6673661557244 :=
  .step 980503 (.zero _ _) row34_357 (by decide +kernel)

private theorem row34_359 : Good 34 1 19 360067308037 6691982328575 :=
  .step 982161 (.zero _ _) row34_358 (by decide +kernel)

private theorem row34_360 : Good 34 1 18 379282921232 6672239674743 :=
  .step 980472 (.zero _ _) row34_190 (by decide +kernel)

private theorem row34_361 : Good 34 1 17 399559005748 6632301130353 :=
  .step 978714 (.zero _ _) row34_206 (by decide +kernel)

private theorem row34_362 : Good 34 1 15 443635645557 6484640544396 :=
  .step 974851 (.zero _ _) row34_220 (by decide +kernel)

private theorem row34_363 : Good 34 1 16 420954179235 6570018702415 :=
  .step 976810 (.zero _ _) row34_362 (by decide +kernel)

private theorem row34_364 : Good 34 1 15 443533938362 6483130056828 :=
  .step 974775 (.zero _ _) row34_235 (by decide +kernel)

private theorem row34_365 : Good 34 1 14 467251217960 6367575673494 :=
  .step 972589 (.zero _ _) row34_248 (by decide +kernel)

private theorem row34_366 : Good 34 1 13 492402485233 6223914650057 :=
  .step 970274 (.zero _ _) row34_260 (by decide +kernel)

private theorem row34_367 : Good 34 1 1 941805464513 894951603213 :=
  .step 851776 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_368 : Good 34 1 2 890030499233 1697369487736 :=
  .step 904756 (.zero _ _) row34_367 (by decide +kernel)

private theorem row34_369 : Good 34 1 3 841948216993 2415198224692 :=
  .step 921609 (.zero _ _) row34_368 (by decide +kernel)

private theorem row34_370 : Good 34 1 4 796945558252 3055443344796 :=
  .step 932045 (.zero _ _) row34_369 (by decide +kernel)

private theorem row34_371 : Good 34 1 5 754674791610 3624449626743 :=
  .step 939650 (.zero _ _) row34_370 (by decide +kernel)

private theorem row34_372 : Good 34 1 6 714890757986 4128046976329 :=
  .step 945752 (.zero _ _) row34_371 (by decide +kernel)

private theorem row34_373 : Good 34 1 7 677389604164 4571549419275 :=
  .step 950693 (.zero _ _) row34_372 (by decide +kernel)

private theorem row34_374 : Good 34 1 8 642007084255 4959900115203 :=
  .step 954987 (.zero _ _) row34_373 (by decide +kernel)

private theorem row34_375 : Good 34 1 9 608596665770 5297643814546 :=
  .step 958725 (.zero _ _) row34_374 (by decide +kernel)

private theorem row34_376 : Good 34 1 10 577028325007 5588982970840 :=
  .step 962037 (.zero _ _) row34_375 (by decide +kernel)

private theorem row34_377 : Good 34 1 11 547184956984 5837806166114 :=
  .step 965012 (.zero _ _) row34_376 (by decide +kernel)

private theorem row34_378 : Good 34 1 12 518959946451 6047712488413 :=
  .step 967712 (.zero _ _) row34_377 (by decide +kernel)

private theorem row34_379 : Good 34 1 11 546581400389 5831296331416 :=
  .step 964851 (.zero _ _) row34_281 (by decide +kernel)

private theorem row34_380 : Good 34 1 1 940610594357 893695846444 :=
  .step 833580 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_381 : Good 34 1 2 888801365271 1694900009076 :=
  .step 902909 (.zero _ _) row34_380 (by decide +kernel)

private theorem row34_382 : Good 34 1 3 840736691925 2411598229646 :=
  .step 920620 (.zero _ _) row34_381 (by decide +kernel)

private theorem row34_383 : Good 34 1 4 795767780901 3050805990154 :=
  .step 931366 (.zero _ _) row34_382 (by decide +kernel)

private theorem row34_384 : Good 34 1 5 753537439241 3618869266665 :=
  .step 939132 (.zero _ _) row34_383 (by decide +kernel)

private theorem row34_385 : Good 34 1 6 713796724671 4121615577402 :=
  .step 945334 (.zero _ _) row34_384 (by decide +kernel)

private theorem row34_386 : Good 34 1 7 676339856957 4564355224617 :=
  .step 950342 (.zero _ _) row34_385 (by decide +kernel)

private theorem row34_387 : Good 34 1 8 641001542608 4952026338411 :=
  .step 954684 (.zero _ _) row34_386 (by decide +kernel)

private theorem row34_388 : Good 34 1 9 607634677168 5289168957405 :=
  .step 958459 (.zero _ _) row34_387 (by decide +kernel)

private theorem row34_389 : Good 34 1 10 576108871834 5579980520460 :=
  .step 961800 (.zero _ _) row34_388 (by decide +kernel)

private theorem row34_390 : Good 34 1 1 939317461006 892405865362 :=
  .step 814695 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_391 : Good 34 1 2 887526775458 1692408206620 :=
  .step 901937 (.zero _ _) row34_390 (by decide +kernel)

private theorem row34_392 : Good 34 1 3 839505915097 2408008222609 :=
  .step 920111 (.zero _ _) row34_391 (by decide +kernel)

private theorem row34_393 : Good 34 1 4 794587086241 3046221964302 :=
  .step 931021 (.zero _ _) row34_392 (by decide +kernel)

private theorem row34_394 : Good 34 1 5 752408259854 3613391207850 :=
  .step 938870 (.zero _ _) row34_393 (by decide +kernel)

private theorem row34_395 : Good 34 1 6 712714488354 4115313476097 :=
  .step 945017 (.zero _ _) row34_394 (by decide +kernel)

private theorem row34_396 : Good 34 1 7 675307810221 4557339642225 :=
  .step 950165 (.zero _ _) row34_395 (by decide +kernel)

private theorem row34_397 : Good 34 1 8 640018059519 4944380042662 :=
  .step 954531 (.zero _ _) row34_396 (by decide +kernel)

private theorem row34_398 : Good 34 1 9 606697972653 5280969128845 :=
  .step 958325 (.zero _ _) row34_397 (by decide +kernel)

private theorem row34_399 : Good 34 2 1 943456126647 896931829248 :=
  .step 878178 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_400 : Good 34 2 2 891893742352 1701396897486 :=
  .step 910388 (.zero _ _) row34_399 (by decide +kernel)

private theorem row34_401 : Good 34 2 3 843869135405 2421202721372 :=
  .step 924821 (.zero _ _) row34_400 (by decide +kernel)

private theorem row34_402 : Good 34 2 4 798866907321 3063307547795 :=
  .step 934301 (.zero _ _) row34_401 (by decide +kernel)

private theorem row34_403 : Good 34 2 5 756568530005 3634037647124 :=
  .step 941393 (.zero _ _) row34_402 (by decide +kernel)

private theorem row34_404 : Good 34 2 6 716741151443 4139216041891 :=
  .step 947168 (.zero _ _) row34_403 (by decide +kernel)

private theorem row34_405 : Good 34 2 7 679190873714 4584179090552 :=
  .step 951974 (.zero _ _) row34_404 (by decide +kernel)

private theorem row34_406 : Good 34 2 8 643750670222 4973829997240 :=
  .step 956022 (.zero _ _) row34_405 (by decide +kernel)

private theorem row34_407 : Good 34 2 9 641824163741 5599370862653 :=
  .step 959637 row34_398 row34_406 (by decide +kernel)

private theorem row34_408 : Good 34 2 10 638418204019 6205791950402 :=
  .step 962853 row34_389 row34_407 (by decide +kernel)

private theorem row34_409 : Good 34 2 11 633671927351 6790434174920 :=
  .step 965749 row34_379 row34_408 (by decide +kernel)

private theorem row34_410 : Good 34 2 12 627759007832 7351556666851 :=
  .step 968433 row34_378 row34_409 (by decide +kernel)

private theorem row34_411 : Good 34 2 13 620798412181 7887351368747 :=
  .step 970848 row34_366 row34_410 (by decide +kernel)

private theorem row34_412 : Good 34 2 14 612919558670 8396595793291 :=
  .step 973080 row34_365 row34_411 (by decide +kernel)

private theorem row34_413 : Good 34 2 15 604245867818 8878463656993 :=
  .step 975193 row34_364 row34_412 (by decide +kernel)

private theorem row34_414 : Good 34 2 16 594877746909 9332228075614 :=
  .step 977130 row34_363 row34_413 (by decide +kernel)

private theorem row34_415 : Good 34 2 17 584912829889 9757496422042 :=
  .step 978981 row34_361 row34_414 (by decide +kernel)

private theorem row34_416 : Good 34 2 18 574439221242 10154078625686 :=
  .step 980692 row34_360 row34_415 (by decide +kernel)

private theorem row34_417 : Good 34 2 19 563537731284 10521985477624 :=
  .step 982340 row34_359 row34_416 (by decide +kernel)

private theorem row34_418 : Good 34 2 20 552281142751 10861380345820 :=
  .step 983902 row34_340 row34_417 (by decide +kernel)

private theorem row34_419 : Good 34 2 21 540735571195 11172569995397 :=
  .step 985386 row34_338 row34_418 (by decide +kernel)

private theorem row34_420 : Good 34 2 22 528957738445 11455913259270 :=
  .step 986774 row34_339 row34_419 (by decide +kernel)

private theorem row34_421 : Good 34 2 23 517005519061 11712018189408 :=
  .step 988125 row34_336 row34_420 (by decide +kernel)

private theorem row34_422 : Good 34 2 24 504925301243 11941445929574 :=
  .step 989418 row34_337 row34_421 (by decide +kernel)

private theorem row34_423 : Good 34 2 25 492764202646 12144959608781 :=
  .step 990657 row34_334 row34_422 (by decide +kernel)

private theorem row34_424 : Good 34 2 26 480559751711 12323260788373 :=
  .step 991848 row34_335 row34_423 (by decide +kernel)

private theorem row34_425 : Good 34 2 27 468350300974 12477223179758 :=
  .step 992993 row34_332 row34_424 (by decide +kernel)

private theorem row34_426 : Good 34 2 28 456165898957 12607641949831 :=
  .step 994096 row34_333 row34_425 (by decide +kernel)

private theorem row34_427 : Good 34 1 25 263813184576 6480052799370 :=
  .step 990590 (.zero _ _) row34_337 (by decide +kernel)

private theorem row34_428 : Good 34 1 23 292554424127 6602342974125 :=
  .step 988027 (.zero _ _) row34_339 (by decide +kernel)

private theorem row34_429 : Good 34 1 24 277776825560 6545860069673 :=
  .step 989324 (.zero _ _) row34_428 (by decide +kernel)

private theorem row34_430 : Good 34 1 21 324513131160 6676913048048 :=
  .step 985224 (.zero _ _) row34_340 (by decide +kernel)

private theorem row34_431 : Good 34 1 22 308078986107 6645626983421 :=
  .step 986646 (.zero _ _) row34_430 (by decide +kernel)

private theorem row34_432 : Good 34 1 20 341781340318 6692021583022 :=
  .step 983732 (.zero _ _) row34_359 (by decide +kernel)

private theorem row34_433 : Good 34 1 21 324448524513 6675563537262 :=
  .step 985197 (.zero _ _) row34_432 (by decide +kernel)

private theorem row34_434 : Good 34 1 19 359991307748 6690547563236 :=
  .step 982132 (.zero _ _) row34_360 (by decide +kernel)

private theorem row34_435 : Good 34 1 18 379202796378 6670808236599 :=
  .step 980440 (.zero _ _) row34_361 (by decide +kernel)

private theorem row34_436 : Good 34 1 17 399471357195 6630823979661 :=
  .step 978680 (.zero _ _) row34_363 (by decide +kernel)

private theorem row34_437 : Good 34 1 16 420856878930 6568477268985 :=
  .step 976774 (.zero _ _) row34_364 (by decide +kernel)

private theorem row34_438 : Good 34 1 1 942334485701 895543478440 :=
  .step 860073 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_439 : Good 34 1 2 890601063015 1698554749262 :=
  .step 906063 (.zero _ _) row34_438 (by decide +kernel)

private theorem row34_440 : Good 34 1 3 842523488217 2416947034314 :=
  .step 922329 (.zero _ _) row34_439 (by decide +kernel)

private theorem row34_441 : Good 34 1 4 797512890682 3057716127920 :=
  .step 932544 (.zero _ _) row34_440 (by decide +kernel)

private theorem row34_442 : Good 34 1 5 755228353127 3627203743234 :=
  .step 940033 (.zero _ _) row34_441 (by decide +kernel)

private theorem row34_443 : Good 34 1 6 715427455905 4131239048746 :=
  .step 946061 (.zero _ _) row34_442 (by decide +kernel)

private theorem row34_444 : Good 34 1 7 677907908577 4575137304967 :=
  .step 950954 (.zero _ _) row34_443 (by decide +kernel)

private theorem row34_445 : Good 34 1 8 642506185773 4963842807315 :=
  .step 955211 (.zero _ _) row34_444 (by decide +kernel)

private theorem row34_446 : Good 34 1 9 609076338541 5301902845336 :=
  .step 958923 (.zero _ _) row34_445 (by decide +kernel)

private theorem row34_447 : Good 34 1 10 577488627009 5593521779003 :=
  .step 962214 (.zero _ _) row34_446 (by decide +kernel)

private theorem row34_448 : Good 34 1 11 547626118412 5842590031994 :=
  .step 965171 (.zero _ _) row34_447 (by decide +kernel)

private theorem row34_449 : Good 34 1 12 519382365488 6052709186513 :=
  .step 967857 (.zero _ _) row34_448 (by decide +kernel)

private theorem row34_450 : Good 34 1 13 492660900354 6227228994241 :=
  .step 970363 (.zero _ _) row34_449 (by decide +kernel)

private theorem row34_451 : Good 34 1 14 467370285438 6369221620369 :=
  .step 972631 (.zero _ _) row34_450 (by decide +kernel)

private theorem row34_452 : Good 34 1 15 443427115943 6481545653391 :=
  .step 974736 (.zero _ _) row34_451 (by decide +kernel)

private theorem row34_453 : Good 34 1 14 467123089498 6365806923806 :=
  .step 972548 (.zero _ _) row34_366 (by decide +kernel)

private theorem row34_454 : Good 34 1 13 492256716358 6222049199708 :=
  .step 970229 (.zero _ _) row34_378 (by decide +kernel)

private theorem row34_455 : Good 34 1 12 518791487564 6045726097030 :=
  .step 967663 (.zero _ _) row34_271 (by decide +kernel)

private theorem row34_456 : Good 34 1 11 546306790001 5828344528600 :=
  .step 964798 (.zero _ _) row34_389 (by decide +kernel)

private theorem row34_457 : Good 34 1 10 575741920297 5576403981405 :=
  .step 961740 (.zero _ _) row34_290 (by decide +kernel)

private theorem row34_458 : Good 34 1 9 605674636014 5272039461307 :=
  .step 958258 (.zero _ _) row34_298 (by decide +kernel)

private theorem row34_459 : Good 34 2 1 943381918064 896832202996 :=
  .step 876958 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_460 : Good 34 2 2 891803987036 1701190255206 :=
  .step 910022 (.zero _ _) row34_459 (by decide +kernel)

private theorem row34_461 : Good 34 2 3 843773500845 2420890400095 :=
  .step 924603 (.zero _ _) row34_460 (by decide +kernel)

private theorem row34_462 : Good 34 2 4 798769304792 3062894446025 :=
  .step 934146 (.zero _ _) row34_461 (by decide +kernel)

private theorem row34_463 : Good 34 2 5 756470946463 3633530011891 :=
  .step 941272 (.zero _ _) row34_462 (by decide +kernel)

private theorem row34_464 : Good 34 2 6 716644761324 4138620838080 :=
  .step 947069 (.zero _ _) row34_463 (by decide +kernel)

private theorem row34_465 : Good 34 2 7 679096431278 4583503769941 :=
  .step 951891 (.zero _ _) row34_464 (by decide +kernel)

private theorem row34_466 : Good 34 2 8 643658591028 4973081562400 :=
  .step 955949 (.zero _ _) row34_465 (by decide +kernel)

private theorem row34_467 : Good 34 2 9 641683540165 5598090089804 :=
  .step 959573 row34_458 row34_466 (by decide +kernel)

private theorem row34_468 : Good 34 2 10 638265654870 6204252761221 :=
  .step 962795 row34_457 row34_467 (by decide +kernel)

private theorem row34_469 : Good 34 2 11 633512827191 6788672587626 :=
  .step 965697 row34_456 row34_468 (by decide +kernel)

private theorem row34_470 : Good 34 2 12 627599147268 7349629035904 :=
  .step 968385 row34_455 row34_469 (by decide +kernel)

private theorem row34_471 : Good 34 2 13 620638977049 7885271512234 :=
  .step 970804 row34_454 row34_470 (by decide +kernel)

private theorem row34_472 : Good 34 2 14 612761422750 8394376641995 :=
  .step 973040 row34_453 row34_471 (by decide +kernel)

private theorem row34_473 : Good 34 2 15 604090038904 8876122629840 :=
  .step 975155 row34_452 row34_472 (by decide +kernel)

private theorem row34_474 : Good 34 2 16 594724582007 9329775296782 :=
  .step 977094 row34_437 row34_473 (by decide +kernel)

private theorem row34_475 : Good 34 2 17 584762688881 9754943130902 :=
  .step 978948 row34_436 row34_474 (by decide +kernel)

private theorem row34_476 : Good 34 2 18 574292332341 10151434784034 :=
  .step 980661 row34_435 row34_475 (by decide +kernel)

private theorem row34_477 : Good 34 2 19 563394131395 10519258102290 :=
  .step 982310 row34_434 row34_476 (by decide +kernel)

private theorem row34_478 : Good 34 2 20 552141098757 10858581177276 :=
  .step 983874 row34_432 row34_477 (by decide +kernel)

private theorem row34_479 : Good 34 2 21 540595587970 11169632689834 :=
  .step 985332 row34_433 row34_478 (by decide +kernel)

private theorem row34_480 : Good 34 2 22 528821529545 11452919467137 :=
  .step 986748 row34_431 row34_479 (by decide +kernel)

private theorem row34_481 : Good 34 2 23 516873108727 11708975881533 :=
  .step 988101 row34_428 row34_480 (by decide +kernel)

private theorem row34_482 : Good 34 2 24 504796615445 11938360860549 :=
  .step 989394 row34_429 row34_481 (by decide +kernel)

private theorem row34_483 : Good 34 2 25 492639283155 12141840161936 :=
  .step 990635 row34_427 row34_482 (by decide +kernel)

private theorem row34_484 : Good 34 1 23 292497436743 6601037945100 :=
  .step 988002 (.zero _ _) row34_431 (by decide +kernel)

private theorem row34_485 : Good 34 1 24 277722376417 6544558857196 :=
  .step 989300 (.zero _ _) row34_484 (by decide +kernel)

private theorem row34_486 : Good 34 1 22 308017240232 6644275718123 :=
  .step 986620 (.zero _ _) row34_433 (by decide +kernel)

private theorem row34_487 : Good 34 1 20 341708705742 6690578103446 :=
  .step 983704 (.zero _ _) row34_434 (by decide +kernel)

private theorem row34_488 : Good 34 1 21 324379122623 6674115215661 :=
  .step 985170 (.zero _ _) row34_487 (by decide +kernel)

private theorem row34_489 : Good 34 1 19 359914699112 6689102805373 :=
  .step 982102 (.zero _ _) row34_435 (by decide +kernel)

private theorem row34_490 : Good 34 1 20 341635476258 6689124228103 :=
  .step 983675 (.zero _ _) row34_489 (by decide +kernel)

private theorem row34_491 : Good 34 1 18 379119002503 6669312855272 :=
  .step 980409 (.zero _ _) row34_436 (by decide +kernel)

private theorem row34_492 : Good 34 1 19 359834608289 6687593911593 :=
  .step 982072 (.zero _ _) row34_491 (by decide +kernel)

private theorem row34_493 : Good 34 1 17 399377627061 6629246143470 :=
  .step 978613 (.zero _ _) row34_437 (by decide +kernel)

private theorem row34_494 : Good 34 1 18 379029417436 6667715853793 :=
  .step 980377 (.zero _ _) row34_493 (by decide +kernel)

private theorem row34_495 : Good 34 1 16 420754725251 6566860912516 :=
  .step 976738 (.zero _ _) row34_452 (by decide +kernel)

private theorem row34_496 : Good 34 1 17 399279978975 6627604238376 :=
  .step 978579 (.zero _ _) row34_495 (by decide +kernel)

private theorem row34_497 : Good 34 1 15 443313262828 6479859147925 :=
  .step 974698 (.zero _ _) row34_365 (by decide +kernel)

private theorem row34_498 : Good 34 1 16 420645900693 6565141088164 :=
  .step 976702 (.zero _ _) row34_497 (by decide +kernel)

private theorem row34_499 : Good 34 1 15 443190813339 6478047650527 :=
  .step 974660 (.zero _ _) row34_453 (by decide +kernel)

private theorem row34_500 : Good 34 1 13 492095751111 6219992361972 :=
  .step 970184 (.zero _ _) row34_455 (by decide +kernel)

private theorem row34_501 : Good 34 1 14 466830057218 6361770323433 :=
  .step 972465 (.zero _ _) row34_500 (by decide +kernel)

private theorem row34_502 : Good 34 1 1 941317856583 894428339280 :=
  .step 844261 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_503 : Good 34 1 2 889520571859 1696333712455 :=
  .step 903848 (.zero _ _) row34_502 (by decide +kernel)

private theorem row34_504 : Good 34 1 3 841441655948 2413681803623 :=
  .step 921119 (.zero _ _) row34_503 (by decide +kernel)

private theorem row34_505 : Good 34 1 4 796450675302 3053483862753 :=
  .step 931708 (.zero _ _) row34_504 (by decide +kernel)

private theorem row34_506 : Good 34 1 5 754195171013 3622085793865 :=
  .step 939392 (.zero _ _) row34_505 (by decide +kernel)

private theorem row34_507 : Good 34 1 6 714428136513 4125317166842 :=
  .step 945544 (.zero _ _) row34_506 (by decide +kernel)

private theorem row34_508 : Good 34 1 7 676944712646 4568490615679 :=
  .step 950518 (.zero _ _) row34_507 (by decide +kernel)

private theorem row34_509 : Good 34 1 8 641580131362 4956547456964 :=
  .step 954836 (.zero _ _) row34_508 (by decide +kernel)

private theorem row34_510 : Good 34 1 9 608187540407 5294030466367 :=
  .step 958592 (.zero _ _) row34_509 (by decide +kernel)

private theorem row34_511 : Good 34 1 10 576636752095 5585140361538 :=
  .step 961919 (.zero _ _) row34_510 (by decide +kernel)

private theorem row34_512 : Good 34 1 11 546810499781 5833763342076 :=
  .step 964905 (.zero _ _) row34_511 (by decide +kernel)

private theorem row34_513 : Good 34 1 12 518602095272 6043496499613 :=
  .step 967614 (.zero _ _) row34_512 (by decide +kernel)

private theorem row34_514 : Good 34 1 13 491913782206 6217670641642 :=
  .step 970095 (.zero _ _) row34_513 (by decide +kernel)

private theorem row34_515 : Good 34 1 12 518383460188 6040926844369 :=
  .step 967565 (.zero _ _) row34_379 (by decide +kernel)

private theorem row34_516 : Good 34 1 10 575217073265 5571298729914 :=
  .step 961681 (.zero _ _) row34_398 (by decide +kernel)

private theorem row34_517 : Good 34 1 11 545457965201 5819246615008 :=
  .step 964690 (.zero _ _) row34_516 (by decide +kernel)

private theorem row34_518 : Good 34 1 10 574244977284 5561862400529 :=
  .step 961621 (.zero _ _) row34_458 (by decide +kernel)

private theorem row34_519 : Good 34 2 1 943221830661 896621769192 :=
  .step 874337 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_520 : Good 34 2 2 891612604430 1700755021320 :=
  .step 909275 (.zero _ _) row34_519 (by decide +kernel)

private theorem row34_521 : Good 34 2 3 843570794829 2420234126444 :=
  .step 924163 (.zero _ _) row34_520 (by decide +kernel)

private theorem row34_522 : Good 34 2 4 798563134307 3062027660518 :=
  .step 933833 (.zero _ _) row34_521 (by decide +kernel)

private theorem row34_523 : Good 34 2 5 756265309641 3632466100192 :=
  .step 941028 (.zero _ _) row34_522 (by decide +kernel)

private theorem row34_524 : Good 34 2 6 716442023527 4137374695856 :=
  .step 946870 (.zero _ _) row34_523 (by decide +kernel)

private theorem row34_525 : Good 34 2 7 678898036858 4582090770535 :=
  .step 951723 (.zero _ _) row34_524 (by decide +kernel)

private theorem row34_526 : Good 34 2 8 643465420434 4971516939525 :=
  .step 955803 (.zero _ _) row34_525 (by decide +kernel)

private theorem row34_527 : Good 34 2 9 610002898681 5310223311373 :=
  .step 959444 (.zero _ _) row34_526 (by decide +kernel)

private theorem row34_528 : Good 34 2 10 608149284576 5901030288717 :=
  .step 962680 row34_518 row34_527 (by decide +kernel)

private theorem row34_529 : Good 34 2 11 604908797955 6472540587422 :=
  .step 965593 row34_517 row34_528 (by decide +kernel)

private theorem row34_530 : Good 34 2 12 600448156472 7022802440971 :=
  .step 968290 row34_515 row34_529 (by decide +kernel)

private theorem row34_531 : Good 34 2 13 594866152836 7549599167388 :=
  .step 970717 row34_514 row34_530 (by decide +kernel)

private theorem row34_532 : Good 34 2 14 588295549923 8051546192701 :=
  .step 972958 row34_501 row34_531 (by decide +kernel)

private theorem row34_533 : Good 34 2 15 580864387760 8527685723988 :=
  .step 975080 row34_499 row34_532 (by decide +kernel)

private theorem row34_534 : Good 34 2 16 572674697621 8977129285437 :=
  .step 977023 row34_498 row34_533 (by decide +kernel)

private theorem row34_535 : Good 34 2 17 563827459099 9399356809776 :=
  .step 978881 row34_496 row34_534 (by decide +kernel)

private theorem row34_536 : Good 34 2 18 554414050000 9794061830798 :=
  .step 980598 row34_494 row34_535 (by decide +kernel)

private theorem row34_537 : Good 34 2 19 544518218862 10161144500952 :=
  .step 982251 row34_492 row34_536 (by decide +kernel)

private theorem row34_538 : Good 34 2 20 534215692232 10500668627976 :=
  .step 983817 row34_490 row34_537 (by decide +kernel)

private theorem row34_539 : Good 34 2 21 523575321516 10812848110761 :=
  .step 985305 row34_488 row34_538 (by decide +kernel)

private theorem row34_540 : Good 34 2 22 512659737553 11098029018620 :=
  .step 986723 row34_486 row34_539 (by decide +kernel)

private theorem row34_541 : Good 34 2 23 501525496051 11356663557574 :=
  .step 988076 row34_484 row34_540 (by decide +kernel)

private theorem row34_542 : Good 34 2 24 490221194317 11589236027857 :=
  .step 989371 row34_485 row34_541 (by decide +kernel)

private theorem row34_543 : Good 34 1 22 307950942113 6642826122799 :=
  .step 986594 (.zero _ _) row34_488 (by decide +kernel)

private theorem row34_544 : Good 34 1 21 324309156164 6672656476206 :=
  .step 985143 (.zero _ _) row34_490 (by decide +kernel)

private theorem row34_545 : Good 34 2 21 523571496775 10812768044111 :=
  .step 985278 row34_544 row34_538 (by decide +kernel)

private theorem row34_546 : Good 34 2 22 512652476096 11097869752938 :=
  .step 986697 row34_543 row34_545 (by decide +kernel)

private theorem row34_547 : Good 34 1 20 341558959270 6687606550868 :=
  .step 983647 (.zero _ _) row34_492 (by decide +kernel)

private theorem row34_548 : Good 34 1 19 359749021074 6685983120174 :=
  .step 982042 (.zero _ _) row34_494 (by decide +kernel)

private theorem row34_549 : Good 34 1 18 378936114299 6666054374235 :=
  .step 980345 (.zero _ _) row34_496 (by decide +kernel)

private theorem row34_550 : Good 34 1 17 399176021611 6625858237736 :=
  .step 978546 (.zero _ _) row34_498 (by decide +kernel)

private theorem row34_551 : Good 34 1 16 420528919676 6563294605673 :=
  .step 976666 (.zero _ _) row34_499 (by decide +kernel)

private theorem row34_552 : Good 34 1 14 466983793495 6363886680447 :=
  .step 972507 (.zero _ _) row34_454 (by decide +kernel)

private theorem row34_553 : Good 34 1 15 443057745609 6476081620366 :=
  .step 974621 (.zero _ _) row34_552 (by decide +kernel)

private theorem row34_554 : Good 34 1 14 466656420951 6359383369244 :=
  .step 972424 (.zero _ _) row34_514 (by decide +kernel)

private theorem row34_555 : Good 34 1 13 491705224682 6215013702528 :=
  .step 970050 (.zero _ _) row34_515 (by decide +kernel)

private theorem row34_556 : Good 34 1 12 518121663122 6037854942892 :=
  .step 967516 (.zero _ _) row34_456 (by decide +kernel)

private theorem row34_557 : Good 34 1 11 544534583988 5809375448806 :=
  .step 964636 (.zero _ _) row34_518 (by decide +kernel)

private theorem row34_558 : Good 34 2 1 943135027356 896510057663 :=
  .step 872922 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_559 : Good 34 2 2 891510048923 1700524637802 :=
  .step 908893 (.zero _ _) row34_558 (by decide +kernel)

private theorem row34_560 : Good 34 2 3 843462796131 2419887481477 :=
  .step 923940 (.zero _ _) row34_559 (by decide +kernel)

private theorem row34_561 : Good 34 2 4 798453688728 3061570584648 :=
  .step 933675 (.zero _ _) row34_560 (by decide +kernel)

private theorem row34_562 : Good 34 2 5 756156467923 3631906027425 :=
  .step 940906 (.zero _ _) row34_561 (by decide +kernel)

private theorem row34_563 : Good 34 2 6 716334929037 4136719436856 :=
  .step 946770 (.zero _ _) row34_562 (by decide +kernel)

private theorem row34_564 : Good 34 2 7 678793377285 4581348311017 :=
  .step 951638 (.zero _ _) row34_563 (by decide +kernel)

private theorem row34_565 : Good 34 2 8 643363658450 4970695565485 :=
  .step 955730 (.zero _ _) row34_564 (by decide +kernel)

private theorem row34_566 : Good 34 2 9 609904279777 5309330689706 :=
  .step 959379 (.zero _ _) row34_565 (by decide +kernel)

private theorem row34_567 : Good 34 2 10 578286341247 5601461517829 :=
  .step 962622 (.zero _ _) row34_566 (by decide +kernel)

private theorem row34_568 : Good 34 2 11 576541638714 6160074865552 :=
  .step 965541 row34_557 row34_567 (by decide +kernel)

private theorem row34_569 : Good 34 2 12 573529771602 6699772172738 :=
  .step 968242 row34_556 row34_568 (by decide +kernel)

private theorem row34_570 : Good 34 2 13 569321293315 7217842689897 :=
  .step 970673 row34_555 row34_569 (by decide +kernel)

private theorem row34_571 : Good 34 2 14 564052489432 7712737532056 :=
  .step 972917 row34_554 row34_570 (by decide +kernel)

private theorem row34_572 : Good 34 2 15 557855828797 8183360498500 :=
  .step 975042 row34_553 row34_571 (by decide +kernel)

private theorem row34_573 : Good 34 2 16 550836020503 8628673341223 :=
  .step 976988 row34_551 row34_572 (by decide +kernel)

private theorem row34_574 : Good 34 2 17 543097520034 9048029080823 :=
  .step 978848 row34_550 row34_573 (by decide +kernel)

private theorem row34_575 : Good 34 2 18 534735059491 9441004987540 :=
  .step 980566 row34_549 row34_574 (by decide +kernel)

private theorem row34_576 : Good 34 2 19 525835442595 9807391747026 :=
  .step 982221 row34_548 row34_575 (by decide +kernel)

private theorem row34_577 : Good 34 2 20 516477501931 10147156119152 :=
  .step 983789 row34_547 row34_576 (by decide +kernel)

private theorem row34_578 : Good 34 1 19 359659905156 6684307639879 :=
  .step 982012 (.zero _ _) row34_549 (by decide +kernel)

private theorem row34_579 : Good 34 1 18 378836823629 6664288176714 :=
  .step 980313 (.zero _ _) row34_550 (by decide +kernel)

private theorem row34_580 : Good 34 1 17 399064303605 6623984038560 :=
  .step 978512 (.zero _ _) row34_551 (by decide +kernel)

private theorem row34_581 : Good 34 1 16 420401863767 6561291535444 :=
  .step 976630 (.zero _ _) row34_553 (by decide +kernel)

private theorem row34_582 : Good 34 1 15 442911001243 6473916341226 :=
  .step 974583 (.zero _ _) row34_501 (by decide +kernel)

private theorem row34_583 : Good 34 1 14 466457537350 6356653184161 :=
  .step 972382 (.zero _ _) row34_555 (by decide +kernel)

private theorem row34_584 : Good 34 1 13 491455727462 6211840019668 :=
  .step 970005 (.zero _ _) row34_556 (by decide +kernel)

private theorem row34_585 : Good 34 1 11 545957240028 5824593948786 :=
  .step 964744 (.zero _ _) row34_457 (by decide +kernel)

private theorem row34_586 : Good 34 1 12 517788794180 6033955530240 :=
  .step 967467 (.zero _ _) row34_585 (by decide +kernel)

private theorem row34_587 : Good 34 2 1 943043089269 896393440952 :=
  .step 871428 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_588 : Good 34 2 2 891402358648 1700284725811 :=
  .step 908506 (.zero _ _) row34_587 (by decide +kernel)

private theorem row34_589 : Good 34 2 3 843349887760 2419527189526 :=
  .step 923716 (.zero _ _) row34_588 (by decide +kernel)

private theorem row34_590 : Good 34 2 4 798339549403 3061096046846 :=
  .step 933516 (.zero _ _) row34_589 (by decide +kernel)

private theorem row34_591 : Good 34 2 5 756043138708 3631324992048 :=
  .step 940783 (.zero _ _) row34_590 (by decide +kernel)

private theorem row34_592 : Good 34 2 6 716223583749 4136040265818 :=
  .step 946670 (.zero _ _) row34_591 (by decide +kernel)

private theorem row34_593 : Good 34 2 7 678684727503 4580579595889 :=
  .step 951554 (.zero _ _) row34_592 (by decide +kernel)

private theorem row34_594 : Good 34 2 8 643258079826 4969845381706 :=
  .step 955656 (.zero _ _) row34_593 (by decide +kernel)

private theorem row34_595 : Good 34 2 9 609802076202 5308407557402 :=
  .step 959315 (.zero _ _) row34_594 (by decide +kernel)

private theorem row34_596 : Good 34 2 10 578187629900 5600473026272 :=
  .step 962564 (.zero _ _) row34_595 (by decide +kernel)

private theorem row34_597 : Good 34 2 11 576447939416 6159044403602 :=
  .step 965488 row34_557 row34_596 (by decide +kernel)

private theorem row34_598 : Good 34 2 12 573423602572 6698499775212 :=
  .step 968195 row34_586 row34_597 (by decide +kernel)

private theorem row34_599 : Good 34 2 13 569207567092 7216367504786 :=
  .step 970628 row34_584 row34_598 (by decide +kernel)

private theorem row34_600 : Good 34 2 14 563934187216 7711086167586 :=
  .step 972877 row34_583 row34_599 (by decide +kernel)

private theorem row34_601 : Good 34 2 15 557735840742 8181566825993 :=
  .step 975004 row34_582 row34_600 (by decide +kernel)

private theorem row34_602 : Good 34 2 16 550715425693 8626751110983 :=
  .step 976952 row34_581 row34_601 (by decide +kernel)

private theorem row34_603 : Good 34 2 17 542977123093 9045990589657 :=
  .step 978814 row34_580 row34_602 (by decide +kernel)

private theorem row34_604 : Good 34 2 18 534615486832 9438861736335 :=
  .step 980535 row34_579 row34_603 (by decide +kernel)

private theorem row34_605 : Good 34 2 19 525717160977 9805154082573 :=
  .step 982191 row34_578 row34_604 (by decide +kernel)

private theorem row34_606 : Good 34 1 18 378730187732 6662393369280 :=
  .step 980282 (.zero _ _) row34_580 (by decide +kernel)

private theorem row34_607 : Good 34 1 17 398943025313 6621951784292 :=
  .step 978478 (.zero _ _) row34_581 (by decide +kernel)

private theorem row34_608 : Good 34 1 16 420261831026 6559086574634 :=
  .step 976594 (.zero _ _) row34_582 (by decide +kernel)

private theorem row34_609 : Good 34 1 15 442745353783 6471475336389 :=
  .step 974544 (.zero _ _) row34_554 (by decide +kernel)

private theorem row34_610 : Good 34 1 14 466219841692 6353394795050 :=
  .step 972341 (.zero _ _) row34_584 (by decide +kernel)

private theorem row34_611 : Good 34 1 12 517313927351 6028401965868 :=
  .step 967418 (.zero _ _) row34_517 (by decide +kernel)

private theorem row34_612 : Good 34 1 13 490687219709 6202088086452 :=
  .step 969915 (.zero _ _) row34_611 (by decide +kernel)

private theorem row34_613 : Good 34 1 12 516436840184 6018161972076 :=
  .step 967369 (.zero _ _) row34_557 (by decide +kernel)

private theorem row34_614 : Good 34 2 1 942945287497 896271198110 :=
  .step 869844 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_615 : Good 34 2 2 891288844387 1700033953968 :=
  .step 908114 (.zero _ _) row34_614 (by decide +kernel)

private theorem row34_616 : Good 34 2 3 843231319333 2419151053812 :=
  .step 923489 (.zero _ _) row34_615 (by decide +kernel)

private theorem row34_617 : Good 34 2 4 798220006105 3060601283946 :=
  .step 933356 (.zero _ _) row34_616 (by decide +kernel)

private theorem row34_618 : Good 34 2 5 755924649480 3630719727979 :=
  .step 940659 (.zero _ _) row34_617 (by decide +kernel)

private theorem row34_619 : Good 34 2 6 716107310793 4135333227654 :=
  .step 946569 (.zero _ _) row34_618 (by decide +kernel)

private theorem row34_620 : Good 34 2 7 678571371413 4579779722928 :=
  .step 951469 (.zero _ _) row34_619 (by decide +kernel)

private theorem row34_621 : Good 34 2 8 643148076162 4968961644380 :=
  .step 955583 (.zero _ _) row34_620 (by decide +kernel)

private theorem row34_622 : Good 34 2 9 609695645117 5307448255922 :=
  .step 959250 (.zero _ _) row34_621 (by decide +kernel)

private theorem row34_623 : Good 34 2 10 578084910626 5599446346726 :=
  .step 962506 (.zero _ _) row34_622 (by decide +kernel)

private theorem row34_624 : Good 34 2 11 548199348762 5848849267910 :=
  .step 965436 (.zero _ _) row34_623 (by decide +kernel)

private theorem row34_625 : Good 34 2 12 546561589482 6377065121984 :=
  .step 968099 row34_613 row34_624 (by decide +kernel)

private theorem row34_626 : Good 34 2 13 543687431946 6885807180788 :=
  .step 970540 row34_612 row34_625 (by decide +kernel)

private theorem row34_627 : Good 34 2 14 539711449012 7373393303688 :=
  .step 972836 row34_610 row34_626 (by decide +kernel)

private theorem row34_628 : Good 34 2 15 534745031417 7838297733419 :=
  .step 974966 row34_609 row34_627 (by decide +kernel)

private theorem row34_629 : Good 34 2 16 528892532833 8279298273302 :=
  .step 976917 row34_608 row34_628 (by decide +kernel)

private theorem row34_630 : Good 34 2 17 522261386477 8695617493210 :=
  .step 978781 row34_607 row34_629 (by decide +kernel)

private theorem row34_631 : Good 34 2 18 514949392694 9086714711030 :=
  .step 980503 row34_606 row34_630 (by decide +kernel)

private theorem row34_632 : Good 34 1 17 398809432976 6619715754862 :=
  .step 978444 (.zero _ _) row34_608 (by decide +kernel)

private theorem row34_633 : Good 34 2 17 522254350617 8695498641248 :=
  .step 978747 row34_632 row34_629 (by decide +kernel)

private theorem row34_634 : Good 34 1 15 442555753297 6468685021410 :=
  .step 974505 (.zero _ _) row34_583 (by decide +kernel)

private theorem row34_635 : Good 34 1 16 419923166145 6553763987152 :=
  .step 976522 (.zero _ _) row34_634 (by decide +kernel)

private theorem row34_636 : Good 34 1 13 491138817434 6207814961511 :=
  .step 969960 (.zero _ _) row34_586 (by decide +kernel)

private theorem row34_637 : Good 34 1 14 465918171299 6349265275102 :=
  .step 972299 (.zero _ _) row34_636 (by decide +kernel)

private theorem row34_638 : Good 34 1 15 442042235064 6461143169886 :=
  .step 974428 (.zero _ _) row34_637 (by decide +kernel)

private theorem row34_639 : Good 34 1 14 465488755725 6343395494526 :=
  .step 972258 (.zero _ _) row34_612 (by decide +kernel)

private theorem row34_640 : Good 34 1 13 489854081322 6191539430589 :=
  .step 969869 (.zero _ _) row34_613 (by decide +kernel)

private theorem row34_641 : Good 34 2 1 942728924373 896006847148 :=
  .step 866359 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_642 : Good 34 2 2 891041186783 1699493829750 :=
  .step 907312 (.zero _ _) row34_641 (by decide +kernel)

private theorem row34_643 : Good 34 2 3 842974462098 2418343500444 :=
  .step 923031 (.zero _ _) row34_642 (by decide +kernel)

private theorem row34_644 : Good 34 2 4 797962159852 3059541438500 :=
  .step 933034 (.zero _ _) row34_643 (by decide +kernel)

private theorem row34_645 : Good 34 2 5 755669863835 3629425484022 :=
  .step 940410 (.zero _ _) row34_644 (by decide +kernel)

private theorem row34_646 : Good 34 2 6 715857897196 4133823690928 :=
  .step 946367 (.zero _ _) row34_645 (by decide +kernel)

private theorem row34_647 : Good 34 2 7 678325462174 4578051602179 :=
  .step 951213 (.zero _ _) row34_646 (by decide +kernel)

private theorem row34_648 : Good 34 2 8 642909805252 4967054318259 :=
  .step 955435 (.zero _ _) row34_647 (by decide +kernel)

private theorem row34_649 : Good 34 2 9 609465437761 5305379963269 :=
  .step 959119 (.zero _ _) row34_648 (by decide +kernel)

private theorem row34_650 : Good 34 2 10 577863027557 5597235039584 :=
  .step 962390 (.zero _ _) row34_649 (by decide +kernel)

private theorem row34_651 : Good 34 2 11 547985825720 5846511293171 :=
  .step 965330 (.zero _ _) row34_650 (by decide +kernel)

private theorem row34_652 : Good 34 2 12 519727536120 6056811984013 :=
  .step 968002 (.zero _ _) row34_651 (by decide +kernel)

private theorem row34_653 : Good 34 2 13 518190790237 6556356974316 :=
  .step 970496 row34_640 row34_652 (by decide +kernel)

private theorem row34_654 : Good 34 2 14 515485669990 7036424932775 :=
  .step 972754 row34_639 row34_653 (by decide +kernel)

private theorem row34_655 : Good 34 2 15 511723616965 7495301591382 :=
  .step 974851 row34_638 row34_654 (by decide +kernel)

private theorem row34_656 : Good 34 2 16 507030355579 7931913894537 :=
  .step 976845 row34_635 row34_655 (by decide +kernel)

private theorem row34_657 : Good 34 1 15 441633919027 6455157897091 :=
  .step 974389 (.zero _ _) row34_639 (by decide +kernel)

private theorem row34_658 : Good 34 1 14 464697370916 6332593738950 :=
  .step 972216 (.zero _ _) row34_640 (by decide +kernel)

private theorem row34_659 : Good 34 2 1 942608206773 895862671091 :=
  .step 864426 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_660 : Good 34 2 2 890905004988 1699200596962 :=
  .step 906902 (.zero _ _) row34_659 (by decide +kernel)

private theorem row34_661 : Good 34 2 3 842834195935 2417906409554 :=
  .step 922799 (.zero _ _) row34_660 (by decide +kernel)

private theorem row34_662 : Good 34 2 4 797821985456 3058969181935 :=
  .step 932872 (.zero _ _) row34_661 (by decide +kernel)

private theorem row34_663 : Good 34 2 5 755531795420 3628727995524 :=
  .step 940285 (.zero _ _) row34_662 (by decide +kernel)

private theorem row34_664 : Good 34 2 6 715723078114 4133011501536 :=
  .step 946266 (.zero _ _) row34_663 (by decide +kernel)

private theorem row34_665 : Good 34 2 7 678194496560 4577134957167 :=
  .step 951127 (.zero _ _) row34_664 (by decide +kernel)

private theorem row34_666 : Good 34 2 8 642783042800 4966043201734 :=
  .step 955360 (.zero _ _) row34_665 (by decide +kernel)

private theorem row34_667 : Good 34 2 9 609343121180 5304284491694 :=
  .step 959054 (.zero _ _) row34_666 (by decide +kernel)

private theorem row34_668 : Good 34 2 10 577745216731 5596064281748 :=
  .step 962331 (.zero _ _) row34_667 (by decide +kernel)

private theorem row34_669 : Good 34 2 11 547872550742 5845274217424 :=
  .step 965277 (.zero _ _) row34_668 (by decide +kernel)

private theorem row34_670 : Good 34 2 12 519618773692 6055517053730 :=
  .step 967954 (.zero _ _) row34_669 (by decide +kernel)

private theorem row34_671 : Good 34 2 13 492887471310 6230143587394 :=
  .step 970452 (.zero _ _) row34_670 (by decide +kernel)

private theorem row34_672 : Good 34 2 14 491440455814 6702671160866 :=
  .step 972713 row34_658 row34_671 (by decide +kernel)

private theorem row34_673 : Good 34 2 15 488889080560 7155758299518 :=
  .step 974813 row34_657 row34_672 (by decide +kernel)

private theorem row34_674 : Good 34 2 1 942334485701 895543478440 :=
  .step 860073 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_675 : Good 34 2 2 890601063015 1698554749262 :=
  .step 906063 (.zero _ _) row34_674 (by decide +kernel)

private theorem row34_676 : Good 34 2 3 842523488217 2416947034314 :=
  .step 922329 (.zero _ _) row34_675 (by decide +kernel)

private theorem row34_677 : Good 34 2 4 797512890682 3057716127920 :=
  .step 932544 (.zero _ _) row34_676 (by decide +kernel)

private theorem row34_678 : Good 34 2 5 755228353127 3627203743234 :=
  .step 940033 (.zero _ _) row34_677 (by decide +kernel)

private theorem row34_679 : Good 34 2 6 715427455905 4131239048746 :=
  .step 946061 (.zero _ _) row34_678 (by decide +kernel)

private theorem row34_680 : Good 34 2 7 677907908577 4575137304967 :=
  .step 950954 (.zero _ _) row34_679 (by decide +kernel)

private theorem row34_681 : Good 34 2 8 642506185773 4963842807315 :=
  .step 955211 (.zero _ _) row34_680 (by decide +kernel)

private theorem row34_682 : Good 34 2 9 609076338541 5301902845336 :=
  .step 958923 (.zero _ _) row34_681 (by decide +kernel)

private theorem row34_683 : Good 34 2 10 577488627009 5593521779003 :=
  .step 962214 (.zero _ _) row34_682 (by decide +kernel)

private theorem row34_684 : Good 34 2 11 547626118412 5842590031994 :=
  .step 965171 (.zero _ _) row34_683 (by decide +kernel)

private theorem row34_685 : Good 34 2 12 519382365488 6052709186513 :=
  .step 967857 (.zero _ _) row34_684 (by decide +kernel)

private theorem row34_686 : Good 34 2 13 492660900354 6227228994241 :=
  .step 970363 (.zero _ _) row34_685 (by decide +kernel)

private theorem row34_687 : Good 34 2 14 467370285438 6369221620369 :=
  .step 972631 (.zero _ _) row34_686 (by decide +kernel)

private theorem row34_688 : Good 34 2 1 942177179530 895364348668 :=
  .step 857590 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_689 : Good 34 2 2 890429236479 1698194382378 :=
  .step 905634 (.zero _ _) row34_688 (by decide +kernel)

private theorem row34_690 : Good 34 2 3 842349200508 2416413727423 :=
  .step 922091 (.zero _ _) row34_689 (by decide +kernel)

private theorem row34_691 : Good 34 2 4 797340375836 3057021573159 :=
  .step 932379 (.zero _ _) row34_690 (by decide +kernel)

private theorem row34_692 : Good 34 2 5 755059575764 3626360658466 :=
  .step 939906 (.zero _ _) row34_691 (by decide +kernel)

private theorem row34_693 : Good 34 2 6 715263468825 4130260435025 :=
  .step 945958 (.zero _ _) row34_692 (by decide +kernel)

private theorem row34_694 : Good 34 2 7 677749306868 4574036231815 :=
  .step 950868 (.zero _ _) row34_693 (by decide +kernel)

private theorem row34_695 : Good 34 2 8 642353267642 4962631753053 :=
  .step 955137 (.zero _ _) row34_694 (by decide +kernel)

private theorem row34_696 : Good 34 2 9 608929196009 5300593409212 :=
  .step 958857 (.zero _ _) row34_695 (by decide +kernel)

private theorem row34_697 : Good 34 2 10 577347279458 5592125182271 :=
  .step 962155 (.zero _ _) row34_696 (by decide +kernel)

private theorem row34_698 : Good 34 2 11 547490525353 5841116962413 :=
  .step 965118 (.zero _ _) row34_697 (by decide +kernel)

private theorem row34_699 : Good 34 2 12 519252437410 6051169683486 :=
  .step 967809 (.zero _ _) row34_698 (by decide +kernel)

private theorem row34_700 : Good 34 2 13 492536481691 6225632009264 :=
  .step 970318 (.zero _ _) row34_699 (by decide +kernel)

private theorem row34_701 : Good 34 2 1 942002272930 895168418935 :=
  .step 854845 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_702 : Good 34 2 2 890240439380 1697801948644 :=
  .step 905199 (.zero _ _) row34_701 (by decide +kernel)

private theorem row34_703 : Good 34 2 3 842158758927 2415834564178 :=
  .step 921851 (.zero _ _) row34_702 (by decide +kernel)

private theorem row34_704 : Good 34 2 4 797152479600 3056268629165 :=
  .step 932212 (.zero _ _) row34_703 (by decide +kernel)

private theorem row34_705 : Good 34 2 5 754876191106 3625448066152 :=
  .step 939778 (.zero _ _) row34_704 (by decide +kernel)

private theorem row34_706 : Good 34 2 6 715085645408 4129202615411 :=
  .step 945855 (.zero _ _) row34_705 (by decide +kernel)

private theorem row34_707 : Good 34 2 7 677577558116 4572847141224 :=
  .step 950781 (.zero _ _) row34_706 (by decide +kernel)

private theorem row34_708 : Good 34 2 8 642187854849 4961324885332 :=
  .step 955062 (.zero _ _) row34_707 (by decide +kernel)

private theorem row34_709 : Good 34 2 9 608770209756 5299181597510 :=
  .step 958791 (.zero _ _) row34_708 (by decide +kernel)

private theorem row34_710 : Good 34 2 10 577194703166 5590620544675 :=
  .step 962096 (.zero _ _) row34_709 (by decide +kernel)

private theorem row34_711 : Good 34 2 11 547344284862 5839531008920 :=
  .step 965065 (.zero _ _) row34_710 (by decide +kernel)

private theorem row34_712 : Good 34 2 12 519112383958 6049512879948 :=
  .step 967760 (.zero _ _) row34_711 (by decide +kernel)

private theorem row34_713 : Good 34 2 1 941580353098 894707782051 :=
  .step 848291 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_714 : Good 34 2 2 889793367649 1696885447492 :=
  .step 904305 (.zero _ _) row34_713 (by decide +kernel)

private theorem row34_715 : Good 34 2 3 841711853926 2414488285736 :=
  .step 921365 (.zero _ _) row34_714 (by decide +kernel)

private theorem row34_716 : Good 34 2 4 796714151683 3054524767600 :=
  .step 931877 (.zero _ _) row34_715 (by decide +kernel)

private theorem row34_717 : Good 34 2 5 754450207206 3623340491936 :=
  .step 939522 (.zero _ _) row34_716 (by decide +kernel)

private theorem row34_718 : Good 34 2 6 714673869514 4126764986604 :=
  .step 945648 (.zero _ _) row34_717 (by decide +kernel)

private theorem row34_719 : Good 34 2 7 677180841965 4570111990345 :=
  .step 950606 (.zero _ _) row34_718 (by decide +kernel)

private theorem row34_720 : Good 34 2 8 641806558346 4958323454434 :=
  .step 954911 (.zero _ _) row34_719 (by decide +kernel)

private theorem row34_721 : Good 34 2 9 608404395557 5295943760807 :=
  .step 958659 (.zero _ _) row34_720 (by decide +kernel)

private theorem row34_722 : Good 34 2 10 576844192853 5587174167802 :=
  .step 961978 (.zero _ _) row34_721 (by decide +kernel)

private theorem row34_723 : Good 34 2 11 547008764793 5835902122193 :=
  .step 964958 (.zero _ _) row34_722 (by decide +kernel)

private theorem row34_724 : Good 34 2 1 941003103000 894099109841 :=
  .step 839476 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_725 : Good 34 2 2 889197898350 1695687141045 :=
  .step 903382 (.zero _ _) row34_724 (by decide +kernel)

private theorem row34_726 : Good 34 2 3 841124130008 2412740038168 :=
  .step 920870 (.zero _ _) row34_725 (by decide +kernel)

private theorem row34_727 : Good 34 2 4 796142358573 3052271638012 :=
  .step 931538 (.zero _ _) row34_726 (by decide +kernel)

private theorem row34_728 : Good 34 2 5 753897718580 3620628057432 :=
  .step 939263 (.zero _ _) row34_727 (by decide +kernel)

private theorem row34_729 : Good 34 2 6 714142186125 4123637828680 :=
  .step 945439 (.zero _ _) row34_728 (by decide +kernel)

private theorem row34_730 : Good 34 2 7 676670477869 4566612813372 :=
  .step 950430 (.zero _ _) row34_729 (by decide +kernel)

private theorem row34_731 : Good 34 2 8 641317556103 4954492937821 :=
  .step 954760 (.zero _ _) row34_730 (by decide +kernel)

private theorem row34_732 : Good 34 2 9 607936452813 5291819942398 :=
  .step 958526 (.zero _ _) row34_731 (by decide +kernel)

private theorem row34_733 : Good 34 2 10 576396824870 5582792644372 :=
  .step 961859 (.zero _ _) row34_732 (by decide +kernel)

private theorem row34_734 : Good 34 2 1 940089852041 893170541203 :=
  .step 825877 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_735 : Good 34 2 2 888283172999 1693881128110 :=
  .step 902427 (.zero _ _) row34_734 (by decide +kernel)

private theorem row34_736 : Good 34 2 3 840234031963 2410126370197 :=
  .step 920367 (.zero _ _) row34_735 (by decide +kernel)

private theorem row34_737 : Good 34 2 4 795284149856 3048922833493 :=
  .step 931194 (.zero _ _) row34_736 (by decide +kernel)

private theorem row34_738 : Good 34 2 5 753073898390 3616615215456 :=
  .step 939001 (.zero _ _) row34_737 (by decide +kernel)

private theorem row34_739 : Good 34 2 6 713353451292 4119029237690 :=
  .step 945229 (.zero _ _) row34_738 (by decide +kernel)

private theorem row34_740 : Good 34 2 7 675916522579 4561472671358 :=
  .step 950253 (.zero _ _) row34_739 (by decide +kernel)

private theorem row34_741 : Good 34 2 8 640597662435 4948881665310 :=
  .step 954608 (.zero _ _) row34_740 (by decide +kernel)

private theorem row34_742 : Good 34 2 9 607249610870 5285793707654 :=
  .step 958392 (.zero _ _) row34_741 (by decide +kernel)

private theorem row34_743 : Good 34 2 1 937809901036 890942272693 :=
  .step 793670 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_744 : Good 34 2 2 886075238630 1689609774692 :=
  .step 901437 (.zero _ _) row34_743 (by decide +kernel)

private theorem row34_745 : Good 34 2 3 838120245892 2404004245085 :=
  .step 919854 (.zero _ _) row34_744 (by decide +kernel)

private theorem row34_746 : Good 34 2 4 793267579361 3041135224067 :=
  .step 930846 (.zero _ _) row34_745 (by decide +kernel)

private theorem row34_747 : Good 34 2 5 751153189212 3607336973846 :=
  .step 938738 (.zero _ _) row34_746 (by decide +kernel)

private theorem row34_748 : Good 34 2 6 711521379156 4108398743446 :=
  .step 944910 (.zero _ _) row34_747 (by decide +kernel)

private theorem row34_749 : Good 34 2 7 674174006476 4549663784310 :=
  .step 950076 (.zero _ _) row34_748 (by decide +kernel)

private theorem row34_750 : Good 34 2 8 638940846598 4936034978070 :=
  .step 954455 (.zero _ _) row34_749 (by decide +kernel)

private theorem row34_751 : Good 34 3 1 943526869012 897028112194 :=
  .step 879344 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_752 : Good 34 3 2 891979994979 1701597081345 :=
  .step 910750 (.zero _ _) row34_751 (by decide +kernel)

private theorem row34_753 : Good 34 3 3 843961354985 2421505613158 :=
  .step 925037 (.zero _ _) row34_752 (by decide +kernel)

private theorem row34_754 : Good 34 3 4 798961276338 3063708731395 :=
  .step 934456 (.zero _ _) row34_753 (by decide +kernel)

private theorem row34_755 : Good 34 3 5 756663008679 3634530903322 :=
  .step 941513 (.zero _ _) row34_754 (by decide +kernel)

private theorem row34_756 : Good 34 3 6 716834560529 4139794594249 :=
  .step 947266 (.zero _ _) row34_755 (by decide +kernel)

private theorem row34_757 : Good 34 3 7 679282528980 4584836208685 :=
  .step 952058 (.zero _ _) row34_756 (by decide +kernel)

private theorem row34_758 : Good 34 3 8 677177648836 5246149394891 :=
  .step 956094 row34_750 row34_757 (by decide +kernel)

private theorem row34_759 : Good 34 3 9 673542061947 5888849513035 :=
  .step 959701 row34_742 row34_758 (by decide +kernel)

private theorem row34_760 : Good 34 3 10 668507401308 6509951846040 :=
  .step 962910 row34_733 row34_759 (by decide +kernel)

private theorem row34_761 : Good 34 3 11 662228793647 7107197181540 :=
  .step 965853 row34_723 row34_760 (by decide +kernel)

private theorem row34_762 : Good 34 3 12 654852084998 7678781124683 :=
  .step 968480 row34_712 row34_761 (by decide +kernel)

private theorem row34_763 : Good 34 3 13 646505500057 8223208209453 :=
  .step 970892 row34_700 row34_762 (by decide +kernel)

private theorem row34_764 : Good 34 3 14 637314034801 8739414863435 :=
  .step 973121 row34_687 row34_763 (by decide +kernel)

private theorem row34_765 : Good 34 3 15 629713952983 9261537781644 :=
  .step 975231 row34_673 row34_764 (by decide +kernel)

private theorem row34_766 : Good 34 3 16 623443752076 9790044051704 :=
  .step 977165 row34_656 row34_765 (by decide +kernel)

private theorem row34_767 : Good 34 3 17 618281360960 10325068573333 :=
  .step 979014 row34_633 row34_766 (by decide +kernel)

private theorem row34_768 : Good 34 3 18 613018543775 10848100756637 :=
  .step 980755 row34_631 row34_767 (by decide +kernel)

private theorem row34_769 : Good 34 3 19 608579120962 11376407167430 :=
  .step 982370 row34_605 row34_768 (by decide +kernel)

private theorem row34_770 : Good 34 3 20 603902646614 11891213220497 :=
  .step 983930 row34_577 row34_769 (by decide +kernel)

private theorem row34_771 : Good 34 3 21 599829836918 12409480912292 :=
  .step 985412 row34_539 row34_770 (by decide +kernel)

private theorem row34_772 : Good 34 3 22 595415610281 12912214217788 :=
  .step 986799 row34_546 row34_771 (by decide +kernel)

private theorem row34_773 : Good 34 3 23 590667649894 13398578368125 :=
  .step 988149 row34_541 row34_772 (by decide +kernel)

private theorem row34_774 : Good 34 3 24 585594437467 13867785379236 :=
  .step 989441 row34_542 row34_773 (by decide +kernel)

private theorem row34_775 : Good 34 3 25 580905160896 14336588169607 :=
  .step 990680 row34_483 row34_774 (by decide +kernel)

private theorem row34_776 : Good 34 3 26 575848833085 14786617389304 :=
  .step 991869 row34_424 row34_775 (by decide +kernel)

private theorem row34_777 : Good 34 3 27 570437996379 15217113921226 :=
  .step 993014 row34_425 row34_776 (by decide +kernel)

private theorem row34_778 : Good 34 3 28 564692274069 15627564082617 :=
  .step 994116 row34_426 row34_777 (by decide +kernel)

private theorem row34_779 : Good 34 3 29 559195521074 16033892042348 :=
  .step 995180 row34_327 row34_778 (by decide +kernel)

private theorem row34_780 : Good 34 3 30 553347218702 16418822518402 :=
  .step 996207 row34_328 row34_779 (by decide +kernel)

private theorem row34_781 : Good 34 3 31 547172073743 16782061115458 :=
  .step 997201 row34_329 row34_780 (by decide +kernel)

private theorem row34_782 : Good 34 3 32 540694408157 17123397925295 :=
  .step 998163 row34_330 row34_781 (by decide +kernel)

private theorem row34_783 : Good 34 3 33 533938075294 17442703200514 :=
  .step 999095 row34_331 row34_782 (by decide +kernel)

private theorem row34_784 : Good 34 1 27 237952769777 6320031776485 :=
  .step 992951 (.zero _ _) row34_335 (by decide +kernel)

private theorem row34_785 : Good 34 1 28 225987566176 6227999757204 :=
  .step 994056 (.zero _ _) row34_784 (by decide +kernel)

private theorem row34_786 : Good 34 2 26 480440870007 12320173419879 :=
  .step 991826 row34_335 row34_483 (by decide +kernel)

private theorem row34_787 : Good 34 2 27 468234971090 12474112849710 :=
  .step 992972 row34_784 row34_786 (by decide +kernel)

private theorem row34_788 : Good 34 2 28 456054049051 12604513721360 :=
  .step 994076 row34_785 row34_787 (by decide +kernel)

private theorem row34_789 : Good 34 1 25 263762396074 6478787406071 :=
  .step 990567 (.zero _ _) row34_429 (by decide +kernel)

private theorem row34_790 : Good 34 2 25 478796360885 11796445951936 :=
  .step 990612 row34_789 row34_542 (by decide +kernel)

private theorem row34_791 : Good 34 1 23 292438454466 6599688362708 :=
  .step 987978 (.zero _ _) row34_486 (by decide +kernel)

private theorem row34_792 : Good 34 2 23 501515351386 11356430909459 :=
  .step 988051 row34_791 row34_546 (by decide +kernel)

private theorem row34_793 : Good 34 1 22 307884108173 6641366115265 :=
  .step 986568 (.zero _ _) row34_544 (by decide +kernel)

private theorem row34_794 : Good 34 1 21 324236069104 6671134076968 :=
  .step 985116 (.zero _ _) row34_547 (by decide +kernel)

private theorem row34_795 : Good 34 1 20 341477225247 6685986976100 :=
  .step 983619 (.zero _ _) row34_548 (by decide +kernel)

private theorem row34_796 : Good 34 2 20 516360814476 10144832529183 :=
  .step 983760 row34_795 row34_605 (by decide +kernel)

private theorem row34_797 : Good 34 2 21 506618066202 10458019460538 :=
  .step 985251 row34_794 row34_796 (by decide +kernel)

private theorem row34_798 : Good 34 2 22 496553930681 10744971462350 :=
  .step 986671 row34_793 row34_797 (by decide +kernel)

private theorem row34_799 : Good 34 1 19 359565106538 6682527137692 :=
  .step 981982 (.zero _ _) row34_579 (by decide +kernel)

private theorem row34_800 : Good 34 2 19 507046243318 9452270582089 :=
  .step 982161 row34_799 row34_631 (by decide +kernel)

private theorem row34_801 : Good 34 1 18 378614459328 6660339222407 :=
  .step 980250 (.zero _ _) row34_607 (by decide +kernel)

private theorem row34_802 : Good 34 1 16 420103862343 6556602246916 :=
  .step 976558 (.zero _ _) row34_609 (by decide +kernel)

private theorem row34_803 : Good 34 1 17 398658841498 6617198111089 :=
  .step 978411 (.zero _ _) row34_802 (by decide +kernel)

private theorem row34_804 : Good 34 1 15 442329353565 6465357515317 :=
  .step 974467 (.zero _ _) row34_610 (by decide +kernel)

private theorem row34_805 : Good 34 2 14 515507818557 7036732666165 :=
  .step 972795 row34_637 row34_653 (by decide +kernel)

private theorem row34_806 : Good 34 2 15 511759476931 7495835229687 :=
  .step 974889 row34_804 row34_805 (by decide +kernel)

private theorem row34_807 : Good 34 2 16 507073784095 7932603295495 :=
  .step 976881 row34_802 row34_806 (by decide +kernel)

private theorem row34_808 : Good 34 2 17 501541157857 8345826155645 :=
  .step 978714 row34_803 row34_807 (by decide +kernel)

private theorem row34_809 : Good 34 2 18 495278643264 8735109289283 :=
  .step 980472 row34_801 row34_808 (by decide +kernel)

private theorem row34_810 : Good 34 1 16 419707553326 6550381452712 :=
  .step 976486 (.zero _ _) row34_804 (by decide +kernel)

private theorem row34_811 : Good 34 2 16 485352082359 7588087154269 :=
  .step 976810 row34_810 row34_673 (by decide +kernel)

private theorem row34_812 : Good 34 1 15 440882185848 6444153756260 :=
  .step 974350 (.zero _ _) row34_658 (by decide +kernel)

private theorem row34_813 : Good 34 2 1 942477361965 895708824354 :=
  .step 862340 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_814 : Good 34 2 2 890758914955 1698888754116 :=
  .step 906486 (.zero _ _) row34_813 (by decide +kernel)

private theorem row34_815 : Good 34 2 3 842684455745 2417442601398 :=
  .step 922565 (.zero _ _) row34_814 (by decide +kernel)

private theorem row34_816 : Good 34 2 4 797672751751 3058362745235 :=
  .step 932708 (.zero _ _) row34_815 (by decide +kernel)

private theorem row34_817 : Good 34 2 5 755385105898 3627989716923 :=
  .step 940159 (.zero _ _) row34_816 (by decide +kernel)

private theorem row34_818 : Good 34 2 6 715580053017 4132152576064 :=
  .step 946164 (.zero _ _) row34_817 (by decide +kernel)

private theorem row34_819 : Good 34 2 7 678055755907 4576166515922 :=
  .step 951041 (.zero _ _) row34_818 (by decide +kernel)

private theorem row34_820 : Good 34 2 8 642648947063 4964976130068 :=
  .step 955286 (.zero _ _) row34_819 (by decide +kernel)

private theorem row34_821 : Good 34 2 9 609213820364 5303128920903 :=
  .step 958988 (.zero _ _) row34_820 (by decide +kernel)

private theorem row34_822 : Good 34 2 10 577620815516 5594830393571 :=
  .step 962273 (.zero _ _) row34_821 (by decide +kernel)

private theorem row34_823 : Good 34 2 11 547753026625 5843971167567 :=
  .step 965224 (.zero _ _) row34_822 (by decide +kernel)

private theorem row34_824 : Good 34 2 12 519504084832 6054153746053 :=
  .step 967906 (.zero _ _) row34_823 (by decide +kernel)

private theorem row34_825 : Good 34 2 13 492777506952 6228727933341 :=
  .step 970407 (.zero _ _) row34_824 (by decide +kernel)

private theorem row34_826 : Good 34 2 14 467481917632 6370766918532 :=
  .step 972672 (.zero _ _) row34_825 (by decide +kernel)

private theorem row34_827 : Good 34 2 15 466119277064 6817792641262 :=
  .step 974775 row34_812 row34_826 (by decide +kernel)

private theorem row34_828 : Good 34 2 14 467251217960 6367575673494 :=
  .step 972589 (.zero _ _) row34_700 (by decide +kernel)

private theorem row34_829 : Good 34 2 13 492402485233 6223914650057 :=
  .step 970274 (.zero _ _) row34_712 (by decide +kernel)

private theorem row34_830 : Good 34 2 1 941805464513 894951603213 :=
  .step 851776 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_831 : Good 34 2 2 890030499233 1697369487736 :=
  .step 904756 (.zero _ _) row34_830 (by decide +kernel)

private theorem row34_832 : Good 34 2 3 841948216993 2415198224692 :=
  .step 921609 (.zero _ _) row34_831 (by decide +kernel)

private theorem row34_833 : Good 34 2 4 796945558252 3055443344796 :=
  .step 932045 (.zero _ _) row34_832 (by decide +kernel)

private theorem row34_834 : Good 34 2 5 754674791610 3624449626743 :=
  .step 939650 (.zero _ _) row34_833 (by decide +kernel)

private theorem row34_835 : Good 34 2 6 714890757986 4128046976329 :=
  .step 945752 (.zero _ _) row34_834 (by decide +kernel)

private theorem row34_836 : Good 34 2 7 677389604164 4571549419275 :=
  .step 950693 (.zero _ _) row34_835 (by decide +kernel)

private theorem row34_837 : Good 34 2 8 642007084255 4959900115203 :=
  .step 954987 (.zero _ _) row34_836 (by decide +kernel)

private theorem row34_838 : Good 34 2 9 608596665770 5297643814546 :=
  .step 958725 (.zero _ _) row34_837 (by decide +kernel)

private theorem row34_839 : Good 34 2 10 577028325007 5588982970840 :=
  .step 962037 (.zero _ _) row34_838 (by decide +kernel)

private theorem row34_840 : Good 34 2 11 547184956984 5837806166114 :=
  .step 965012 (.zero _ _) row34_839 (by decide +kernel)

private theorem row34_841 : Good 34 2 12 518959946451 6047712488413 :=
  .step 967712 (.zero _ _) row34_840 (by decide +kernel)

private theorem row34_842 : Good 34 2 11 546581400389 5831296331416 :=
  .step 964851 (.zero _ _) row34_733 (by decide +kernel)

private theorem row34_843 : Good 34 2 1 940610594357 893695846444 :=
  .step 833580 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_844 : Good 34 2 2 888801365271 1694900009076 :=
  .step 902909 (.zero _ _) row34_843 (by decide +kernel)

private theorem row34_845 : Good 34 2 3 840736691925 2411598229646 :=
  .step 920620 (.zero _ _) row34_844 (by decide +kernel)

private theorem row34_846 : Good 34 2 4 795767780901 3050805990154 :=
  .step 931366 (.zero _ _) row34_845 (by decide +kernel)

private theorem row34_847 : Good 34 2 5 753537439241 3618869266665 :=
  .step 939132 (.zero _ _) row34_846 (by decide +kernel)

private theorem row34_848 : Good 34 2 6 713796724671 4121615577402 :=
  .step 945334 (.zero _ _) row34_847 (by decide +kernel)

private theorem row34_849 : Good 34 2 7 676339856957 4564355224617 :=
  .step 950342 (.zero _ _) row34_848 (by decide +kernel)

private theorem row34_850 : Good 34 2 8 641001542608 4952026338411 :=
  .step 954684 (.zero _ _) row34_849 (by decide +kernel)

private theorem row34_851 : Good 34 2 9 607634677168 5289168957405 :=
  .step 958459 (.zero _ _) row34_850 (by decide +kernel)

private theorem row34_852 : Good 34 2 10 576108871834 5579980520460 :=
  .step 961800 (.zero _ _) row34_851 (by decide +kernel)

private theorem row34_853 : Good 34 2 1 939317461006 892405865362 :=
  .step 814695 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_854 : Good 34 2 2 887526775458 1692408206620 :=
  .step 901937 (.zero _ _) row34_853 (by decide +kernel)

private theorem row34_855 : Good 34 2 3 839505915097 2408008222609 :=
  .step 920111 (.zero _ _) row34_854 (by decide +kernel)

private theorem row34_856 : Good 34 2 4 794587086241 3046221964302 :=
  .step 931021 (.zero _ _) row34_855 (by decide +kernel)

private theorem row34_857 : Good 34 2 5 752408259854 3613391207850 :=
  .step 938870 (.zero _ _) row34_856 (by decide +kernel)

private theorem row34_858 : Good 34 2 6 712714488354 4115313476097 :=
  .step 945017 (.zero _ _) row34_857 (by decide +kernel)

private theorem row34_859 : Good 34 2 7 675307810221 4557339642225 :=
  .step 950165 (.zero _ _) row34_858 (by decide +kernel)

private theorem row34_860 : Good 34 2 8 640018059519 4944380042662 :=
  .step 954531 (.zero _ _) row34_859 (by decide +kernel)

private theorem row34_861 : Good 34 2 9 606697972653 5280969128845 :=
  .step 958325 (.zero _ _) row34_860 (by decide +kernel)

private theorem row34_862 : Good 34 3 1 943456126647 896931829248 :=
  .step 878178 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_863 : Good 34 3 2 891893742352 1701396897486 :=
  .step 910388 (.zero _ _) row34_862 (by decide +kernel)

private theorem row34_864 : Good 34 3 3 843869135405 2421202721372 :=
  .step 924821 (.zero _ _) row34_863 (by decide +kernel)

private theorem row34_865 : Good 34 3 4 798866907321 3063307547795 :=
  .step 934301 (.zero _ _) row34_864 (by decide +kernel)

private theorem row34_866 : Good 34 3 5 756568530005 3634037647124 :=
  .step 941393 (.zero _ _) row34_865 (by decide +kernel)

private theorem row34_867 : Good 34 3 6 716741151443 4139216041891 :=
  .step 947168 (.zero _ _) row34_866 (by decide +kernel)

private theorem row34_868 : Good 34 3 7 679190873714 4584179090552 :=
  .step 951974 (.zero _ _) row34_867 (by decide +kernel)

private theorem row34_869 : Good 34 3 8 643750670222 4973829997240 :=
  .step 956022 (.zero _ _) row34_868 (by decide +kernel)

private theorem row34_870 : Good 34 3 9 641824163741 5599370862653 :=
  .step 959637 row34_861 row34_869 (by decide +kernel)

private theorem row34_871 : Good 34 3 10 638418204019 6205791950402 :=
  .step 962853 row34_852 row34_870 (by decide +kernel)

private theorem row34_872 : Good 34 3 11 633671927351 6790434174920 :=
  .step 965749 row34_842 row34_871 (by decide +kernel)

private theorem row34_873 : Good 34 3 12 627759007832 7351556666851 :=
  .step 968433 row34_841 row34_872 (by decide +kernel)

private theorem row34_874 : Good 34 3 13 620798412181 7887351368747 :=
  .step 970848 row34_829 row34_873 (by decide +kernel)

private theorem row34_875 : Good 34 3 14 612919558670 8396595793291 :=
  .step 973080 row34_828 row34_874 (by decide +kernel)

private theorem row34_876 : Good 34 3 15 605402390109 8895827793375 :=
  .step 975193 row34_827 row34_875 (by decide +kernel)

private theorem row34_877 : Good 34 3 16 599266564710 9402398459238 :=
  .step 977130 row34_811 row34_876 (by decide +kernel)

private theorem row34_878 : Good 34 3 17 594280737112 9916436851356 :=
  .step 978981 row34_808 row34_877 (by decide +kernel)

private theorem row34_879 : Good 34 3 18 589238138041 10419615513731 :=
  .step 980692 row34_809 row34_878 (by decide +kernel)

private theorem row34_880 : Good 34 3 19 585058420178 10929220336397 :=
  .step 982340 row34_800 row34_879 (by decide +kernel)

private theorem row34_881 : Good 34 3 20 581570194102 11444401124896 :=
  .step 983902 row34_796 row34_880 (by decide +kernel)

private theorem row34_882 : Good 34 3 21 577769826057 11946151976682 :=
  .step 985386 row34_797 row34_881 (by decide +kernel)

private theorem row34_883 : Good 34 3 22 573657359378 12433551877887 :=
  .step 986774 row34_798 row34_882 (by decide +kernel)

private theorem row34_884 : Good 34 3 23 570009102075 12923513419551 :=
  .step 988125 row34_792 row34_883 (by decide +kernel)

private theorem row34_885 : Good 34 3 24 565979194428 13397146226647 :=
  .step 989418 row34_542 row34_884 (by decide +kernel)

private theorem row34_886 : Good 34 3 25 561581015171 13853649788319 :=
  .step 990657 row34_790 row34_885 (by decide +kernel)

private theorem row34_887 : Good 34 3 26 557492343604 14309534323570 :=
  .step 991848 row34_786 row34_886 (by decide +kernel)

private theorem row34_888 : Good 34 3 27 552999568144 14746473376580 :=
  .step 992993 row34_787 row34_887 (by decide +kernel)

private theorem row34_889 : Good 34 3 28 548124951439 15163880503621 :=
  .step 994096 row34_788 row34_888 (by decide +kernel)

private theorem row34_890 : Good 34 1 25 263710398507 6477492889098 :=
  .step 990545 (.zero _ _) row34_485 (by decide +kernel)

private theorem row34_891 : Good 34 1 24 277666047448 6543213800911 :=
  .step 989277 (.zero _ _) row34_791 (by decide +kernel)

private theorem row34_892 : Good 34 2 24 490208456454 11588931213469 :=
  .step 989347 row34_891 row34_792 (by decide +kernel)

private theorem row34_893 : Good 34 2 25 478781401397 11796073026487 :=
  .step 990590 row34_890 row34_892 (by decide +kernel)

private theorem row34_894 : Good 34 1 23 292375135350 6598240783381 :=
  .step 987953 (.zero _ _) row34_543 (by decide +kernel)

private theorem row34_895 : Good 34 1 24 277605586659 6541771262098 :=
  .step 989253 (.zero _ _) row34_894 (by decide +kernel)

private theorem row34_896 : Good 34 2 23 486227534874 11006064550392 :=
  .step 988027 row34_894 row34_798 (by decide +kernel)

private theorem row34_897 : Good 34 2 24 475689559206 11241705071462 :=
  .step 989324 row34_895 row34_896 (by decide +kernel)

private theorem row34_898 : Good 34 1 22 307814327642 6639843077624 :=
  .step 986543 (.zero _ _) row34_794 (by decide +kernel)

private theorem row34_899 : Good 34 2 22 496550154728 10744888777358 :=
  .step 986646 row34_898 row34_797 (by decide +kernel)

private theorem row34_900 : Good 34 1 20 341476713887 6685976848300 :=
  .step 983590 (.zero _ _) row34_548 (by decide +kernel)

private theorem row34_901 : Good 34 1 21 324157544362 6669499934132 :=
  .step 985089 (.zero _ _) row34_900 (by decide +kernel)

private theorem row34_902 : Good 34 1 20 341391630697 6684292564487 :=
  .step 983562 (.zero _ _) row34_578 (by decide +kernel)

private theorem row34_903 : Good 34 2 20 498633497058 9792149361605 :=
  .step 983732 row34_902 row34_800 (by decide +kernel)

private theorem row34_904 : Good 34 2 21 489785498294 10106380197214 :=
  .step 985224 row34_901 row34_903 (by decide +kernel)

private theorem row34_905 : Good 34 1 19 359352937051 6678548385131 :=
  .step 981922 (.zero _ _) row34_801 (by decide +kernel)

private theorem row34_906 : Good 34 1 18 378487044716 6658080102519 :=
  .step 980218 (.zero _ _) row34_632 (by decide +kernel)

private theorem row34_907 : Good 34 2 18 495271957926 8734989852171 :=
  .step 980440 row34_906 row34_808 (by decide +kernel)

private theorem row34_908 : Good 34 2 19 488358455916 9099662545345 :=
  .step 982102 row34_905 row34_907 (by decide +kernel)

private theorem row34_909 : Good 34 1 17 398486662393 6614322892090 :=
  .step 978377 (.zero _ _) row34_635 (by decide +kernel)

private theorem row34_910 : Good 34 2 17 480919024200 7998296017778 :=
  .step 978680 row34_909 row34_811 (by decide +kernel)

private theorem row34_911 : Good 34 3 17 593228428584 9898542963040 :=
  .step 978948 row34_910 row34_877 (by decide +kernel)

private theorem row34_912 : Good 34 3 18 588238937878 10401632482420 :=
  .step 980661 row34_907 row34_911 (by decide +kernel)

private theorem row34_913 : Good 34 3 19 583159552163 10893165743423 :=
  .step 982310 row34_908 row34_912 (by decide +kernel)

private theorem row34_914 : Good 34 3 20 578867496401 11390385064328 :=
  .step 983874 row34_903 row34_913 (by decide +kernel)

private theorem row34_915 : Good 34 3 21 574350453306 11874414236555 :=
  .step 985332 row34_904 row34_914 (by decide +kernel)

private theorem row34_916 : Good 34 3 22 570410841022 12362206141569 :=
  .step 986748 row34_899 row34_915 (by decide +kernel)

private theorem row34_917 : Good 34 3 23 566153551096 12834937104757 :=
  .step 988101 row34_896 row34_916 (by decide +kernel)

private theorem row34_918 : Good 34 3 24 561584313231 13291801405247 :=
  .step 989394 row34_897 row34_917 (by decide +kernel)

private theorem row34_919 : Good 34 3 25 557407003155 13749433579926 :=
  .step 990635 row34_893 row34_918 (by decide +kernel)

private theorem row34_920 : Good 34 1 23 292311322624 6596783164165 :=
  .step 987929 (.zero _ _) row34_793 (by decide +kernel)

private theorem row34_921 : Good 34 2 23 486220474393 11005902879998 :=
  .step 988002 row34_920 row34_899 (by decide +kernel)

private theorem row34_922 : Good 34 1 22 307739369200 6638208480668 :=
  .step 986517 (.zero _ _) row34_901 (by decide +kernel)

private theorem row34_923 : Good 34 2 22 480566002832 10395049544997 :=
  .step 986620 row34_922 row34_904 (by decide +kernel)

private theorem row34_924 : Good 34 1 21 324076325940 6667811310312 :=
  .step 985062 (.zero _ _) row34_902 (by decide +kernel)

private theorem row34_925 : Good 34 1 20 341301136049 6682502894600 :=
  .step 983533 (.zero _ _) row34_799 (by decide +kernel)

private theorem row34_926 : Good 34 1 19 359463336623 6680617657224 :=
  .step 981952 (.zero _ _) row34_606 (by decide +kernel)

private theorem row34_927 : Good 34 2 19 507040845464 9452168672784 :=
  .step 982132 row34_926 row34_631 (by decide +kernel)

private theorem row34_928 : Good 34 2 20 498623550161 9791951660463 :=
  .step 983704 row34_925 row34_927 (by decide +kernel)

private theorem row34_929 : Good 34 2 21 489771706804 10106092328487 :=
  .step 985197 row34_924 row34_928 (by decide +kernel)

private theorem row34_930 : Good 34 1 20 341204042081 6680584580189 :=
  .step 983505 (.zero _ _) row34_926 (by decide +kernel)

private theorem row34_931 : Good 34 2 20 480884828606 9439606286481 :=
  .step 983675 row34_930 row34_908 (by decide +kernel)

private theorem row34_932 : Good 34 1 19 359231427506 6676273215771 :=
  .step 981891 (.zero _ _) row34_906 (by decide +kernel)

private theorem row34_933 : Good 34 1 18 378343497610 6655537724523 :=
  .step 980186 (.zero _ _) row34_803 (by decide +kernel)

private theorem row34_934 : Good 34 2 18 475692983678 8385600073580 :=
  .step 980409 row34_933 row34_910 (by decide +kernel)

private theorem row34_935 : Good 34 2 19 469769011138 8749456645842 :=
  .step 982072 row34_932 row34_934 (by decide +kernel)

private theorem row34_936 : Good 34 1 18 378179463436 6652635677694 :=
  .step 980154 (.zero _ _) row34_909 (by decide +kernel)

private theorem row34_937 : Good 34 1 16 419434327907 6546100402615 :=
  .step 976450 (.zero _ _) row34_638 (by decide +kernel)

private theorem row34_938 : Good 34 1 17 398021366390 6606566984722 :=
  .step 978309 (.zero _ _) row34_937 (by decide +kernel)

private theorem row34_939 : Good 34 1 16 419045292507 6540012435124 :=
  .step 976377 (.zero _ _) row34_657 (by decide +kernel)

private theorem row34_940 : Good 34 2 16 463712388240 7245457551275 :=
  .step 976738 row34_939 row34_827 (by decide +kernel)

private theorem row34_941 : Good 34 2 17 460359718782 7652381926854 :=
  .step 978613 row34_938 row34_940 (by decide +kernel)

private theorem row34_942 : Good 34 2 18 456172651331 8037786313258 :=
  .step 980377 row34_936 row34_941 (by decide +kernel)

private theorem row34_943 : Good 34 1 16 418331219917 6528852354753 :=
  .step 976341 (.zero _ _) row34_812 (by decide +kernel)

private theorem row34_944 : Good 34 2 15 443313262828 6479859147925 :=
  .step 974698 (.zero _ _) row34_828 (by decide +kernel)

private theorem row34_945 : Good 34 2 16 442035888427 6902787345291 :=
  .step 976702 row34_943 row34_944 (by decide +kernel)

private theorem row34_946 : Good 34 2 14 467123089498 6365806923806 :=
  .step 972548 (.zero _ _) row34_829 (by decide +kernel)

private theorem row34_947 : Good 34 2 15 443190813339 6478047650527 :=
  .step 974660 (.zero _ _) row34_946 (by decide +kernel)

private theorem row34_948 : Good 34 2 12 518791487564 6045726097030 :=
  .step 967663 (.zero _ _) row34_723 (by decide +kernel)

private theorem row34_949 : Good 34 2 13 492095751111 6219992361972 :=
  .step 970184 (.zero _ _) row34_948 (by decide +kernel)

private theorem row34_950 : Good 34 2 14 466830057218 6361770323433 :=
  .step 972465 (.zero _ _) row34_949 (by decide +kernel)

private theorem row34_951 : Good 34 2 1 941317856583 894428339280 :=
  .step 844261 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_952 : Good 34 2 2 889520571859 1696333712455 :=
  .step 903848 (.zero _ _) row34_951 (by decide +kernel)

private theorem row34_953 : Good 34 2 3 841441655948 2413681803623 :=
  .step 921119 (.zero _ _) row34_952 (by decide +kernel)

private theorem row34_954 : Good 34 2 4 796450675302 3053483862753 :=
  .step 931708 (.zero _ _) row34_953 (by decide +kernel)

private theorem row34_955 : Good 34 2 5 754195171013 3622085793865 :=
  .step 939392 (.zero _ _) row34_954 (by decide +kernel)

private theorem row34_956 : Good 34 2 6 714428136513 4125317166842 :=
  .step 945544 (.zero _ _) row34_955 (by decide +kernel)

private theorem row34_957 : Good 34 2 7 676944712646 4568490615679 :=
  .step 950518 (.zero _ _) row34_956 (by decide +kernel)

private theorem row34_958 : Good 34 2 8 641580131362 4956547456964 :=
  .step 954836 (.zero _ _) row34_957 (by decide +kernel)

private theorem row34_959 : Good 34 2 9 608187540407 5294030466367 :=
  .step 958592 (.zero _ _) row34_958 (by decide +kernel)

private theorem row34_960 : Good 34 2 10 576636752095 5585140361538 :=
  .step 961919 (.zero _ _) row34_959 (by decide +kernel)

private theorem row34_961 : Good 34 2 11 546810499781 5833763342076 :=
  .step 964905 (.zero _ _) row34_960 (by decide +kernel)

private theorem row34_962 : Good 34 2 12 518602095272 6043496499613 :=
  .step 967614 (.zero _ _) row34_961 (by decide +kernel)

private theorem row34_963 : Good 34 2 13 491913782206 6217670641642 :=
  .step 970095 (.zero _ _) row34_962 (by decide +kernel)

private theorem row34_964 : Good 34 2 12 518383460188 6040926844369 :=
  .step 967565 (.zero _ _) row34_842 (by decide +kernel)

private theorem row34_965 : Good 34 2 10 575217073265 5571298729914 :=
  .step 961681 (.zero _ _) row34_861 (by decide +kernel)

private theorem row34_966 : Good 34 2 11 545457965201 5819246615008 :=
  .step 964690 (.zero _ _) row34_965 (by decide +kernel)

private theorem row34_967 : Good 34 2 9 605674636014 5272039461307 :=
  .step 958258 (.zero _ _) row34_750 (by decide +kernel)

private theorem row34_968 : Good 34 2 10 574244977284 5561862400529 :=
  .step 961621 (.zero _ _) row34_967 (by decide +kernel)

private theorem row34_969 : Good 34 3 1 943221830661 896621769192 :=
  .step 874337 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_970 : Good 34 3 2 891612604430 1700755021320 :=
  .step 909275 (.zero _ _) row34_969 (by decide +kernel)

private theorem row34_971 : Good 34 3 3 843570794829 2420234126444 :=
  .step 924163 (.zero _ _) row34_970 (by decide +kernel)

private theorem row34_972 : Good 34 3 4 798563134307 3062027660518 :=
  .step 933833 (.zero _ _) row34_971 (by decide +kernel)

private theorem row34_973 : Good 34 3 5 756265309641 3632466100192 :=
  .step 941028 (.zero _ _) row34_972 (by decide +kernel)

private theorem row34_974 : Good 34 3 6 716442023527 4137374695856 :=
  .step 946870 (.zero _ _) row34_973 (by decide +kernel)

private theorem row34_975 : Good 34 3 7 678898036858 4582090770535 :=
  .step 951723 (.zero _ _) row34_974 (by decide +kernel)

private theorem row34_976 : Good 34 3 8 643465420434 4971516939525 :=
  .step 955803 (.zero _ _) row34_975 (by decide +kernel)

private theorem row34_977 : Good 34 3 9 610002898681 5310223311373 :=
  .step 959444 (.zero _ _) row34_976 (by decide +kernel)

private theorem row34_978 : Good 34 3 10 608149284576 5901030288717 :=
  .step 962680 row34_968 row34_977 (by decide +kernel)

private theorem row34_979 : Good 34 3 11 604908797955 6472540587422 :=
  .step 965593 row34_966 row34_978 (by decide +kernel)

private theorem row34_980 : Good 34 3 12 600448156472 7022802440971 :=
  .step 968290 row34_964 row34_979 (by decide +kernel)

private theorem row34_981 : Good 34 3 13 594866152836 7549599167388 :=
  .step 970717 row34_963 row34_980 (by decide +kernel)

private theorem row34_982 : Good 34 3 14 588295549923 8051546192701 :=
  .step 972958 row34_950 row34_981 (by decide +kernel)

private theorem row34_983 : Good 34 3 15 580864387760 8527685723988 :=
  .step 975080 row34_947 row34_982 (by decide +kernel)

private theorem row34_984 : Good 34 3 16 573768063155 8994579045120 :=
  .step 977023 row34_945 row34_983 (by decide +kernel)

private theorem row34_985 : Good 34 3 17 567981550850 9469712124460 :=
  .step 978881 row34_941 row34_984 (by decide +kernel)

private theorem row34_986 : Good 34 3 18 562286128417 9935067008540 :=
  .step 980598 row34_942 row34_985 (by decide +kernel)

private theorem row34_987 : Good 34 3 19 557580935710 10407919829244 :=
  .step 982251 row34_935 row34_986 (by decide +kernel)

private theorem row34_988 : Good 34 3 20 553686254103 10887630719730 :=
  .step 983817 row34_931 row34_987 (by decide +kernel)

private theorem row34_989 : Good 34 3 21 550445281956 11373338057481 :=
  .step 985305 row34_929 row34_988 (by decide +kernel)

private theorem row34_990 : Good 34 3 22 546906685147 11846118976962 :=
  .step 986723 row34_923 row34_989 (by decide +kernel)

private theorem row34_991 : Good 34 3 23 543837608725 12322693013892 :=
  .step 988076 row34_921 row34_990 (by decide +kernel)

private theorem row34_992 : Good 34 1 21 323989970737 6666017545914 :=
  .step 985035 (.zero _ _) row34_925 (by decide +kernel)

private theorem row34_993 : Good 34 2 21 472927985731 9754756687207 :=
  .step 985170 row34_992 row34_931 (by decide +kernel)

private theorem row34_994 : Good 34 3 21 549591065790 11355448142839 :=
  .step 985278 row34_993 row34_988 (by decide +kernel)

private theorem row34_995 : Good 34 1 20 341098739455 6678506112142 :=
  .step 983476 (.zero _ _) row34_905 (by decide +kernel)

private theorem row34_996 : Good 34 2 20 463233973456 9089525501884 :=
  .step 983647 row34_995 row34_935 (by decide +kernel)

private theorem row34_997 : Good 34 1 19 358938378556 6670794817604 :=
  .step 981831 (.zero _ _) row34_936 (by decide +kernel)

private theorem row34_998 : Good 34 1 17 398281349733 6610898352869 :=
  .step 978343 (.zero _ _) row34_810 (by decide +kernel)

private theorem row34_999 : Good 34 1 18 377983984776 6649181113986 :=
  .step 980122 (.zero _ _) row34_998 (by decide +kernel)

private theorem row34_1000 : Good 34 2 18 456162561715 8037606631576 :=
  .step 980345 row34_999 row34_941 (by decide +kernel)

private theorem row34_1001 : Good 34 2 19 451216837046 8400456724396 :=
  .step 982012 row34_997 row34_1000 (by decide +kernel)

private theorem row34_1002 : Good 34 1 18 377736622277 6644814459061 :=
  .step 980090 (.zero _ _) row34_938 (by decide +kernel)

private theorem row34_1003 : Good 34 1 17 397651486467 6600412008330 :=
  .step 978275 (.zero _ _) row34_939 (by decide +kernel)

private theorem row34_1004 : Good 34 2 17 439770496700 7306480057252 :=
  .step 978546 row34_1003 row34_945 (by decide +kernel)

private theorem row34_1005 : Good 34 2 18 436609687470 7689703278479 :=
  .step 980313 row34_1002 row34_1004 (by decide +kernel)

private theorem row34_1006 : Good 34 2 17 439770569195 7306481274228 :=
  .step 978579 row34_1003 row34_945 (by decide +kernel)

private theorem row34_1007 : Good 34 2 16 420528919676 6563294605673 :=
  .step 976666 (.zero _ _) row34_947 (by decide +kernel)

private theorem row34_1008 : Good 34 2 13 492256716358 6222049199708 :=
  .step 970229 (.zero _ _) row34_841 (by decide +kernel)

private theorem row34_1009 : Good 34 2 14 466983793495 6363886680447 :=
  .step 972507 (.zero _ _) row34_1008 (by decide +kernel)

private theorem row34_1010 : Good 34 2 15 443057745609 6476081620366 :=
  .step 974621 (.zero _ _) row34_1009 (by decide +kernel)

private theorem row34_1011 : Good 34 2 14 466656420951 6359383369244 :=
  .step 972424 (.zero _ _) row34_963 (by decide +kernel)

private theorem row34_1012 : Good 34 2 13 491705224682 6215013702528 :=
  .step 970050 (.zero _ _) row34_964 (by decide +kernel)

private theorem row34_1013 : Good 34 2 11 546306790001 5828344528600 :=
  .step 964798 (.zero _ _) row34_852 (by decide +kernel)

private theorem row34_1014 : Good 34 2 12 518121663122 6037854942892 :=
  .step 967516 (.zero _ _) row34_1013 (by decide +kernel)

private theorem row34_1015 : Good 34 2 11 544534583988 5809375448806 :=
  .step 964636 (.zero _ _) row34_968 (by decide +kernel)

private theorem row34_1016 : Good 34 3 1 943135027356 896510057663 :=
  .step 872922 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1017 : Good 34 3 2 891510048923 1700524637802 :=
  .step 908893 (.zero _ _) row34_1016 (by decide +kernel)

private theorem row34_1018 : Good 34 3 3 843462796131 2419887481477 :=
  .step 923940 (.zero _ _) row34_1017 (by decide +kernel)

private theorem row34_1019 : Good 34 3 4 798453688728 3061570584648 :=
  .step 933675 (.zero _ _) row34_1018 (by decide +kernel)

private theorem row34_1020 : Good 34 3 5 756156467923 3631906027425 :=
  .step 940906 (.zero _ _) row34_1019 (by decide +kernel)

private theorem row34_1021 : Good 34 3 6 716334929037 4136719436856 :=
  .step 946770 (.zero _ _) row34_1020 (by decide +kernel)

private theorem row34_1022 : Good 34 3 7 678793377285 4581348311017 :=
  .step 951638 (.zero _ _) row34_1021 (by decide +kernel)

private theorem row34_1023 : Good 34 3 8 643363658450 4970695565485 :=
  .step 955730 (.zero _ _) row34_1022 (by decide +kernel)

private theorem row34_1024 : Good 34 3 9 609904279777 5309330689706 :=
  .step 959379 (.zero _ _) row34_1023 (by decide +kernel)

private theorem row34_1025 : Good 34 3 10 578286341247 5601461517829 :=
  .step 962622 (.zero _ _) row34_1024 (by decide +kernel)

private theorem row34_1026 : Good 34 3 11 576541638714 6160074865552 :=
  .step 965541 row34_1015 row34_1025 (by decide +kernel)

private theorem row34_1027 : Good 34 3 12 573529771602 6699772172738 :=
  .step 968242 row34_1014 row34_1026 (by decide +kernel)

private theorem row34_1028 : Good 34 3 13 569321293315 7217842689897 :=
  .step 970673 row34_1012 row34_1027 (by decide +kernel)

private theorem row34_1029 : Good 34 3 14 564052489432 7712737532056 :=
  .step 972917 row34_1011 row34_1028 (by decide +kernel)

private theorem row34_1030 : Good 34 3 15 557855828797 8183360498500 :=
  .step 975042 row34_1010 row34_1029 (by decide +kernel)

private theorem row34_1031 : Good 34 3 16 550836020503 8628673341223 :=
  .step 976988 row34_1007 row34_1030 (by decide +kernel)

private theorem row34_1032 : Good 34 3 17 545168869947 9083076762499 :=
  .step 978848 row34_1006 row34_1031 (by decide +kernel)

private theorem row34_1033 : Good 34 3 18 539638813257 9528760622827 :=
  .step 980566 row34_1005 row34_1032 (by decide +kernel)

private theorem row34_1034 : Good 34 3 19 535141758974 9983051579488 :=
  .step 982221 row34_1001 row34_1033 (by decide +kernel)

private theorem row34_1035 : Good 34 3 20 531490133015 10445281009805 :=
  .step 983789 row34_996 row34_1034 (by decide +kernel)

private theorem row34_1036 : Good 34 1 17 396973165510 6589138076548 :=
  .step 978241 (.zero _ _) row34_943 (by decide +kernel)

private theorem row34_1037 : Good 34 2 17 419326588050 6963492792183 :=
  .step 978512 row34_1036 row34_1007 (by decide +kernel)

private theorem row34_1038 : Good 34 2 16 420401863767 6561291535444 :=
  .step 976630 (.zero _ _) row34_1010 (by decide +kernel)

private theorem row34_1039 : Good 34 2 15 442911001243 6473916341226 :=
  .step 974583 (.zero _ _) row34_950 (by decide +kernel)

private theorem row34_1040 : Good 34 2 14 466457537350 6356653184161 :=
  .step 972382 (.zero _ _) row34_1012 (by decide +kernel)

private theorem row34_1041 : Good 34 2 13 491455727462 6211840019668 :=
  .step 970005 (.zero _ _) row34_1014 (by decide +kernel)

private theorem row34_1042 : Good 34 2 10 575741920297 5576403981405 :=
  .step 961740 (.zero _ _) row34_742 (by decide +kernel)

private theorem row34_1043 : Good 34 2 11 545957240028 5824593948786 :=
  .step 964744 (.zero _ _) row34_1042 (by decide +kernel)

private theorem row34_1044 : Good 34 2 12 517788794180 6033955530240 :=
  .step 967467 (.zero _ _) row34_1043 (by decide +kernel)

private theorem row34_1045 : Good 34 3 1 943043089269 896393440952 :=
  .step 871428 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1046 : Good 34 3 2 891402358648 1700284725811 :=
  .step 908506 (.zero _ _) row34_1045 (by decide +kernel)

private theorem row34_1047 : Good 34 3 3 843349887760 2419527189526 :=
  .step 923716 (.zero _ _) row34_1046 (by decide +kernel)

private theorem row34_1048 : Good 34 3 4 798339549403 3061096046846 :=
  .step 933516 (.zero _ _) row34_1047 (by decide +kernel)

private theorem row34_1049 : Good 34 3 5 756043138708 3631324992048 :=
  .step 940783 (.zero _ _) row34_1048 (by decide +kernel)

private theorem row34_1050 : Good 34 3 6 716223583749 4136040265818 :=
  .step 946670 (.zero _ _) row34_1049 (by decide +kernel)

private theorem row34_1051 : Good 34 3 7 678684727503 4580579595889 :=
  .step 951554 (.zero _ _) row34_1050 (by decide +kernel)

private theorem row34_1052 : Good 34 3 8 643258079826 4969845381706 :=
  .step 955656 (.zero _ _) row34_1051 (by decide +kernel)

private theorem row34_1053 : Good 34 3 9 609802076202 5308407557402 :=
  .step 959315 (.zero _ _) row34_1052 (by decide +kernel)

private theorem row34_1054 : Good 34 3 10 578187629900 5600473026272 :=
  .step 962564 (.zero _ _) row34_1053 (by decide +kernel)

private theorem row34_1055 : Good 34 3 11 576447939416 6159044403602 :=
  .step 965488 row34_1015 row34_1054 (by decide +kernel)

private theorem row34_1056 : Good 34 3 12 573423602572 6698499775212 :=
  .step 968195 row34_1044 row34_1055 (by decide +kernel)

private theorem row34_1057 : Good 34 3 13 569207567092 7216367504786 :=
  .step 970628 row34_1041 row34_1056 (by decide +kernel)

private theorem row34_1058 : Good 34 3 14 563934187216 7711086167586 :=
  .step 972877 row34_1040 row34_1057 (by decide +kernel)

private theorem row34_1059 : Good 34 3 15 557735840742 8181566825993 :=
  .step 975004 row34_1039 row34_1058 (by decide +kernel)

private theorem row34_1060 : Good 34 3 16 550715425693 8626751110983 :=
  .step 976952 row34_1038 row34_1059 (by decide +kernel)

private theorem row34_1061 : Good 34 3 17 544011046787 9063473993253 :=
  .step 978814 row34_1037 row34_1060 (by decide +kernel)

private theorem row34_1062 : Good 34 3 18 538539806004 9509062399732 :=
  .step 980535 row34_1005 row34_1061 (by decide +kernel)

private theorem row34_1063 : Good 34 3 19 534098517392 9963316020874 :=
  .step 982191 row34_1001 row34_1062 (by decide +kernel)

private theorem row34_1064 : Good 34 1 18 377384964919 6638613638349 :=
  .step 980058 (.zero _ _) row34_1003 (by decide +kernel)

private theorem row34_1065 : Good 34 2 18 417189474264 7344610375365 :=
  .step 980282 row34_1064 row34_1037 (by decide +kernel)

private theorem row34_1066 : Good 34 2 17 398943025313 6621951784292 :=
  .step 978478 (.zero _ _) row34_1038 (by decide +kernel)

private theorem row34_1067 : Good 34 2 16 420261831026 6559086574634 :=
  .step 976594 (.zero _ _) row34_1039 (by decide +kernel)

private theorem row34_1068 : Good 34 2 15 442745353783 6471475336389 :=
  .step 974544 (.zero _ _) row34_1011 (by decide +kernel)

private theorem row34_1069 : Good 34 2 14 466219841692 6353394795050 :=
  .step 972341 (.zero _ _) row34_1041 (by decide +kernel)

private theorem row34_1070 : Good 34 2 12 517313927351 6028401965868 :=
  .step 967418 (.zero _ _) row34_966 (by decide +kernel)

private theorem row34_1071 : Good 34 2 13 490687219709 6202088086452 :=
  .step 969915 (.zero _ _) row34_1070 (by decide +kernel)

private theorem row34_1072 : Good 34 2 12 516436840184 6018161972076 :=
  .step 967369 (.zero _ _) row34_1015 (by decide +kernel)

private theorem row34_1073 : Good 34 3 1 942945287497 896271198110 :=
  .step 869844 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1074 : Good 34 3 2 891288844387 1700033953968 :=
  .step 908114 (.zero _ _) row34_1073 (by decide +kernel)

private theorem row34_1075 : Good 34 3 3 843231319333 2419151053812 :=
  .step 923489 (.zero _ _) row34_1074 (by decide +kernel)

private theorem row34_1076 : Good 34 3 4 798220006105 3060601283946 :=
  .step 933356 (.zero _ _) row34_1075 (by decide +kernel)

private theorem row34_1077 : Good 34 3 5 755924649480 3630719727979 :=
  .step 940659 (.zero _ _) row34_1076 (by decide +kernel)

private theorem row34_1078 : Good 34 3 6 716107310793 4135333227654 :=
  .step 946569 (.zero _ _) row34_1077 (by decide +kernel)

private theorem row34_1079 : Good 34 3 7 678571371413 4579779722928 :=
  .step 951469 (.zero _ _) row34_1078 (by decide +kernel)

private theorem row34_1080 : Good 34 3 8 643148076162 4968961644380 :=
  .step 955583 (.zero _ _) row34_1079 (by decide +kernel)

private theorem row34_1081 : Good 34 3 9 609695645117 5307448255922 :=
  .step 959250 (.zero _ _) row34_1080 (by decide +kernel)

private theorem row34_1082 : Good 34 3 10 578084910626 5599446346726 :=
  .step 962506 (.zero _ _) row34_1081 (by decide +kernel)

private theorem row34_1083 : Good 34 3 11 548199348762 5848849267910 :=
  .step 965436 (.zero _ _) row34_1082 (by decide +kernel)

private theorem row34_1084 : Good 34 3 12 546561589482 6377065121984 :=
  .step 968099 row34_1072 row34_1083 (by decide +kernel)

private theorem row34_1085 : Good 34 3 13 543687431946 6885807180788 :=
  .step 970540 row34_1071 row34_1084 (by decide +kernel)

private theorem row34_1086 : Good 34 3 14 539711449012 7373393303688 :=
  .step 972836 row34_1069 row34_1085 (by decide +kernel)

private theorem row34_1087 : Good 34 3 15 534745031417 7838297733419 :=
  .step 974966 row34_1068 row34_1086 (by decide +kernel)

private theorem row34_1088 : Good 34 3 16 528892532833 8279298273302 :=
  .step 976917 row34_1067 row34_1087 (by decide +kernel)

private theorem row34_1089 : Good 34 3 17 522261386477 8695617493210 :=
  .step 978781 row34_1066 row34_1088 (by decide +kernel)

private theorem row34_1090 : Good 34 3 18 516908646615 9121733885605 :=
  .step 980503 row34_1065 row34_1089 (by decide +kernel)

private theorem row34_1091 : Good 34 2 17 398809432976 6619715754862 :=
  .step 978444 (.zero _ _) row34_1067 (by decide +kernel)

private theorem row34_1092 : Good 34 3 17 522254350617 8695498641248 :=
  .step 978747 row34_1091 row34_1088 (by decide +kernel)

private theorem row34_1093 : Good 34 2 15 442555753297 6468685021410 :=
  .step 974505 (.zero _ _) row34_1040 (by decide +kernel)

private theorem row34_1094 : Good 34 2 16 419923166145 6553763987152 :=
  .step 976522 (.zero _ _) row34_1093 (by decide +kernel)

private theorem row34_1095 : Good 34 2 13 491138817434 6207814961511 :=
  .step 969960 (.zero _ _) row34_1044 (by decide +kernel)

private theorem row34_1096 : Good 34 2 14 465918171299 6349265275102 :=
  .step 972299 (.zero _ _) row34_1095 (by decide +kernel)

private theorem row34_1097 : Good 34 2 15 442042235064 6461143169886 :=
  .step 974428 (.zero _ _) row34_1096 (by decide +kernel)

private theorem row34_1098 : Good 34 2 14 465488755725 6343395494526 :=
  .step 972258 (.zero _ _) row34_1071 (by decide +kernel)

private theorem row34_1099 : Good 34 2 13 489854081322 6191539430589 :=
  .step 969869 (.zero _ _) row34_1072 (by decide +kernel)

private theorem row34_1100 : Good 34 3 1 942728924373 896006847148 :=
  .step 866359 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1101 : Good 34 3 2 891041186783 1699493829750 :=
  .step 907312 (.zero _ _) row34_1100 (by decide +kernel)

private theorem row34_1102 : Good 34 3 3 842974462098 2418343500444 :=
  .step 923031 (.zero _ _) row34_1101 (by decide +kernel)

private theorem row34_1103 : Good 34 3 4 797962159852 3059541438500 :=
  .step 933034 (.zero _ _) row34_1102 (by decide +kernel)

private theorem row34_1104 : Good 34 3 5 755669863835 3629425484022 :=
  .step 940410 (.zero _ _) row34_1103 (by decide +kernel)

private theorem row34_1105 : Good 34 3 6 715857897196 4133823690928 :=
  .step 946367 (.zero _ _) row34_1104 (by decide +kernel)

private theorem row34_1106 : Good 34 3 7 678325462174 4578051602179 :=
  .step 951213 (.zero _ _) row34_1105 (by decide +kernel)

private theorem row34_1107 : Good 34 3 8 642909805252 4967054318259 :=
  .step 955435 (.zero _ _) row34_1106 (by decide +kernel)

private theorem row34_1108 : Good 34 3 9 609465437761 5305379963269 :=
  .step 959119 (.zero _ _) row34_1107 (by decide +kernel)

private theorem row34_1109 : Good 34 3 10 577863027557 5597235039584 :=
  .step 962390 (.zero _ _) row34_1108 (by decide +kernel)

private theorem row34_1110 : Good 34 3 11 547985825720 5846511293171 :=
  .step 965330 (.zero _ _) row34_1109 (by decide +kernel)

private theorem row34_1111 : Good 34 3 12 519727536120 6056811984013 :=
  .step 968002 (.zero _ _) row34_1110 (by decide +kernel)

private theorem row34_1112 : Good 34 3 13 518190790237 6556356974316 :=
  .step 970496 row34_1099 row34_1111 (by decide +kernel)

private theorem row34_1113 : Good 34 3 14 515485669990 7036424932775 :=
  .step 972754 row34_1098 row34_1112 (by decide +kernel)

private theorem row34_1114 : Good 34 3 15 511723616965 7495301591382 :=
  .step 974851 row34_1097 row34_1113 (by decide +kernel)

private theorem row34_1115 : Good 34 3 16 507030355579 7931913894537 :=
  .step 976845 row34_1094 row34_1114 (by decide +kernel)

private theorem row34_1116 : Good 34 2 15 441633919027 6455157897091 :=
  .step 974389 (.zero _ _) row34_1098 (by decide +kernel)

private theorem row34_1117 : Good 34 2 14 464697370916 6332593738950 :=
  .step 972216 (.zero _ _) row34_1099 (by decide +kernel)

private theorem row34_1118 : Good 34 3 1 942608206773 895862671091 :=
  .step 864426 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1119 : Good 34 3 2 890905004988 1699200596962 :=
  .step 906902 (.zero _ _) row34_1118 (by decide +kernel)

private theorem row34_1120 : Good 34 3 3 842834195935 2417906409554 :=
  .step 922799 (.zero _ _) row34_1119 (by decide +kernel)

private theorem row34_1121 : Good 34 3 4 797821985456 3058969181935 :=
  .step 932872 (.zero _ _) row34_1120 (by decide +kernel)

private theorem row34_1122 : Good 34 3 5 755531795420 3628727995524 :=
  .step 940285 (.zero _ _) row34_1121 (by decide +kernel)

private theorem row34_1123 : Good 34 3 6 715723078114 4133011501536 :=
  .step 946266 (.zero _ _) row34_1122 (by decide +kernel)

private theorem row34_1124 : Good 34 3 7 678194496560 4577134957167 :=
  .step 951127 (.zero _ _) row34_1123 (by decide +kernel)

private theorem row34_1125 : Good 34 3 8 642783042800 4966043201734 :=
  .step 955360 (.zero _ _) row34_1124 (by decide +kernel)

private theorem row34_1126 : Good 34 3 9 609343121180 5304284491694 :=
  .step 959054 (.zero _ _) row34_1125 (by decide +kernel)

private theorem row34_1127 : Good 34 3 10 577745216731 5596064281748 :=
  .step 962331 (.zero _ _) row34_1126 (by decide +kernel)

private theorem row34_1128 : Good 34 3 11 547872550742 5845274217424 :=
  .step 965277 (.zero _ _) row34_1127 (by decide +kernel)

private theorem row34_1129 : Good 34 3 12 519618773692 6055517053730 :=
  .step 967954 (.zero _ _) row34_1128 (by decide +kernel)

private theorem row34_1130 : Good 34 3 13 492887471310 6230143587394 :=
  .step 970452 (.zero _ _) row34_1129 (by decide +kernel)

private theorem row34_1131 : Good 34 3 14 491440455814 6702671160866 :=
  .step 972713 row34_1117 row34_1130 (by decide +kernel)

private theorem row34_1132 : Good 34 3 15 488889080560 7155758299518 :=
  .step 974813 row34_1116 row34_1131 (by decide +kernel)

private theorem row34_1133 : Good 34 3 1 942334485701 895543478440 :=
  .step 860073 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1134 : Good 34 3 2 890601063015 1698554749262 :=
  .step 906063 (.zero _ _) row34_1133 (by decide +kernel)

private theorem row34_1135 : Good 34 3 3 842523488217 2416947034314 :=
  .step 922329 (.zero _ _) row34_1134 (by decide +kernel)

private theorem row34_1136 : Good 34 3 4 797512890682 3057716127920 :=
  .step 932544 (.zero _ _) row34_1135 (by decide +kernel)

private theorem row34_1137 : Good 34 3 5 755228353127 3627203743234 :=
  .step 940033 (.zero _ _) row34_1136 (by decide +kernel)

private theorem row34_1138 : Good 34 3 6 715427455905 4131239048746 :=
  .step 946061 (.zero _ _) row34_1137 (by decide +kernel)

private theorem row34_1139 : Good 34 3 7 677907908577 4575137304967 :=
  .step 950954 (.zero _ _) row34_1138 (by decide +kernel)

private theorem row34_1140 : Good 34 3 8 642506185773 4963842807315 :=
  .step 955211 (.zero _ _) row34_1139 (by decide +kernel)

private theorem row34_1141 : Good 34 3 9 609076338541 5301902845336 :=
  .step 958923 (.zero _ _) row34_1140 (by decide +kernel)

private theorem row34_1142 : Good 34 3 10 577488627009 5593521779003 :=
  .step 962214 (.zero _ _) row34_1141 (by decide +kernel)

private theorem row34_1143 : Good 34 3 11 547626118412 5842590031994 :=
  .step 965171 (.zero _ _) row34_1142 (by decide +kernel)

private theorem row34_1144 : Good 34 3 12 519382365488 6052709186513 :=
  .step 967857 (.zero _ _) row34_1143 (by decide +kernel)

private theorem row34_1145 : Good 34 3 13 492660900354 6227228994241 :=
  .step 970363 (.zero _ _) row34_1144 (by decide +kernel)

private theorem row34_1146 : Good 34 3 14 467370285438 6369221620369 :=
  .step 972631 (.zero _ _) row34_1145 (by decide +kernel)

private theorem row34_1147 : Good 34 3 1 942177179530 895364348668 :=
  .step 857590 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1148 : Good 34 3 2 890429236479 1698194382378 :=
  .step 905634 (.zero _ _) row34_1147 (by decide +kernel)

private theorem row34_1149 : Good 34 3 3 842349200508 2416413727423 :=
  .step 922091 (.zero _ _) row34_1148 (by decide +kernel)

private theorem row34_1150 : Good 34 3 4 797340375836 3057021573159 :=
  .step 932379 (.zero _ _) row34_1149 (by decide +kernel)

private theorem row34_1151 : Good 34 3 5 755059575764 3626360658466 :=
  .step 939906 (.zero _ _) row34_1150 (by decide +kernel)

private theorem row34_1152 : Good 34 3 6 715263468825 4130260435025 :=
  .step 945958 (.zero _ _) row34_1151 (by decide +kernel)

private theorem row34_1153 : Good 34 3 7 677749306868 4574036231815 :=
  .step 950868 (.zero _ _) row34_1152 (by decide +kernel)

private theorem row34_1154 : Good 34 3 8 642353267642 4962631753053 :=
  .step 955137 (.zero _ _) row34_1153 (by decide +kernel)

private theorem row34_1155 : Good 34 3 9 608929196009 5300593409212 :=
  .step 958857 (.zero _ _) row34_1154 (by decide +kernel)

private theorem row34_1156 : Good 34 3 10 577347279458 5592125182271 :=
  .step 962155 (.zero _ _) row34_1155 (by decide +kernel)

private theorem row34_1157 : Good 34 3 11 547490525353 5841116962413 :=
  .step 965118 (.zero _ _) row34_1156 (by decide +kernel)

private theorem row34_1158 : Good 34 3 12 519252437410 6051169683486 :=
  .step 967809 (.zero _ _) row34_1157 (by decide +kernel)

private theorem row34_1159 : Good 34 3 13 492536481691 6225632009264 :=
  .step 970318 (.zero _ _) row34_1158 (by decide +kernel)

private theorem row34_1160 : Good 34 3 1 942002272930 895168418935 :=
  .step 854845 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1161 : Good 34 3 2 890240439380 1697801948644 :=
  .step 905199 (.zero _ _) row34_1160 (by decide +kernel)

private theorem row34_1162 : Good 34 3 3 842158758927 2415834564178 :=
  .step 921851 (.zero _ _) row34_1161 (by decide +kernel)

private theorem row34_1163 : Good 34 3 4 797152479600 3056268629165 :=
  .step 932212 (.zero _ _) row34_1162 (by decide +kernel)

private theorem row34_1164 : Good 34 3 5 754876191106 3625448066152 :=
  .step 939778 (.zero _ _) row34_1163 (by decide +kernel)

private theorem row34_1165 : Good 34 3 6 715085645408 4129202615411 :=
  .step 945855 (.zero _ _) row34_1164 (by decide +kernel)

private theorem row34_1166 : Good 34 3 7 677577558116 4572847141224 :=
  .step 950781 (.zero _ _) row34_1165 (by decide +kernel)

private theorem row34_1167 : Good 34 3 8 642187854849 4961324885332 :=
  .step 955062 (.zero _ _) row34_1166 (by decide +kernel)

private theorem row34_1168 : Good 34 3 9 608770209756 5299181597510 :=
  .step 958791 (.zero _ _) row34_1167 (by decide +kernel)

private theorem row34_1169 : Good 34 3 10 577194703166 5590620544675 :=
  .step 962096 (.zero _ _) row34_1168 (by decide +kernel)

private theorem row34_1170 : Good 34 3 11 547344284862 5839531008920 :=
  .step 965065 (.zero _ _) row34_1169 (by decide +kernel)

private theorem row34_1171 : Good 34 3 12 519112383958 6049512879948 :=
  .step 967760 (.zero _ _) row34_1170 (by decide +kernel)

private theorem row34_1172 : Good 34 3 1 941580353098 894707782051 :=
  .step 848291 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1173 : Good 34 3 2 889793367649 1696885447492 :=
  .step 904305 (.zero _ _) row34_1172 (by decide +kernel)

private theorem row34_1174 : Good 34 3 3 841711853926 2414488285736 :=
  .step 921365 (.zero _ _) row34_1173 (by decide +kernel)

private theorem row34_1175 : Good 34 3 4 796714151683 3054524767600 :=
  .step 931877 (.zero _ _) row34_1174 (by decide +kernel)

private theorem row34_1176 : Good 34 3 5 754450207206 3623340491936 :=
  .step 939522 (.zero _ _) row34_1175 (by decide +kernel)

private theorem row34_1177 : Good 34 3 6 714673869514 4126764986604 :=
  .step 945648 (.zero _ _) row34_1176 (by decide +kernel)

private theorem row34_1178 : Good 34 3 7 677180841965 4570111990345 :=
  .step 950606 (.zero _ _) row34_1177 (by decide +kernel)

private theorem row34_1179 : Good 34 3 8 641806558346 4958323454434 :=
  .step 954911 (.zero _ _) row34_1178 (by decide +kernel)

private theorem row34_1180 : Good 34 3 9 608404395557 5295943760807 :=
  .step 958659 (.zero _ _) row34_1179 (by decide +kernel)

private theorem row34_1181 : Good 34 3 10 576844192853 5587174167802 :=
  .step 961978 (.zero _ _) row34_1180 (by decide +kernel)

private theorem row34_1182 : Good 34 3 11 547008764793 5835902122193 :=
  .step 964958 (.zero _ _) row34_1181 (by decide +kernel)

private theorem row34_1183 : Good 34 3 1 941003103000 894099109841 :=
  .step 839476 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1184 : Good 34 3 2 889197898350 1695687141045 :=
  .step 903382 (.zero _ _) row34_1183 (by decide +kernel)

private theorem row34_1185 : Good 34 3 3 841124130008 2412740038168 :=
  .step 920870 (.zero _ _) row34_1184 (by decide +kernel)

private theorem row34_1186 : Good 34 3 4 796142358573 3052271638012 :=
  .step 931538 (.zero _ _) row34_1185 (by decide +kernel)

private theorem row34_1187 : Good 34 3 5 753897718580 3620628057432 :=
  .step 939263 (.zero _ _) row34_1186 (by decide +kernel)

private theorem row34_1188 : Good 34 3 6 714142186125 4123637828680 :=
  .step 945439 (.zero _ _) row34_1187 (by decide +kernel)

private theorem row34_1189 : Good 34 3 7 676670477869 4566612813372 :=
  .step 950430 (.zero _ _) row34_1188 (by decide +kernel)

private theorem row34_1190 : Good 34 3 8 641317556103 4954492937821 :=
  .step 954760 (.zero _ _) row34_1189 (by decide +kernel)

private theorem row34_1191 : Good 34 3 9 607936452813 5291819942398 :=
  .step 958526 (.zero _ _) row34_1190 (by decide +kernel)

private theorem row34_1192 : Good 34 3 10 576396824870 5582792644372 :=
  .step 961859 (.zero _ _) row34_1191 (by decide +kernel)

private theorem row34_1193 : Good 34 3 1 940089852041 893170541203 :=
  .step 825877 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1194 : Good 34 3 2 888283172999 1693881128110 :=
  .step 902427 (.zero _ _) row34_1193 (by decide +kernel)

private theorem row34_1195 : Good 34 3 3 840234031963 2410126370197 :=
  .step 920367 (.zero _ _) row34_1194 (by decide +kernel)

private theorem row34_1196 : Good 34 3 4 795284149856 3048922833493 :=
  .step 931194 (.zero _ _) row34_1195 (by decide +kernel)

private theorem row34_1197 : Good 34 3 5 753073898390 3616615215456 :=
  .step 939001 (.zero _ _) row34_1196 (by decide +kernel)

private theorem row34_1198 : Good 34 3 6 713353451292 4119029237690 :=
  .step 945229 (.zero _ _) row34_1197 (by decide +kernel)

private theorem row34_1199 : Good 34 3 7 675916522579 4561472671358 :=
  .step 950253 (.zero _ _) row34_1198 (by decide +kernel)

private theorem row34_1200 : Good 34 3 8 640597662435 4948881665310 :=
  .step 954608 (.zero _ _) row34_1199 (by decide +kernel)

private theorem row34_1201 : Good 34 3 9 607249610870 5285793707654 :=
  .step 958392 (.zero _ _) row34_1200 (by decide +kernel)

private theorem row34_1202 : Good 34 3 1 937809901036 890942272693 :=
  .step 793670 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1203 : Good 34 3 2 886075238630 1689609774692 :=
  .step 901437 (.zero _ _) row34_1202 (by decide +kernel)

private theorem row34_1204 : Good 34 3 3 838120245892 2404004245085 :=
  .step 919854 (.zero _ _) row34_1203 (by decide +kernel)

private theorem row34_1205 : Good 34 3 4 793267579361 3041135224067 :=
  .step 930846 (.zero _ _) row34_1204 (by decide +kernel)

private theorem row34_1206 : Good 34 3 5 751153189212 3607336973846 :=
  .step 938738 (.zero _ _) row34_1205 (by decide +kernel)

private theorem row34_1207 : Good 34 3 6 711521379156 4108398743446 :=
  .step 944910 (.zero _ _) row34_1206 (by decide +kernel)

private theorem row34_1208 : Good 34 3 7 674174006476 4549663784310 :=
  .step 950076 (.zero _ _) row34_1207 (by decide +kernel)

private theorem row34_1209 : Good 34 3 8 638940846598 4936034978070 :=
  .step 954455 (.zero _ _) row34_1208 (by decide +kernel)

private theorem row34_1210 : Good 34 4 1 943526869012 897028112194 :=
  .step 879344 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1211 : Good 34 4 2 891979994979 1701597081345 :=
  .step 910750 (.zero _ _) row34_1210 (by decide +kernel)

private theorem row34_1212 : Good 34 4 3 843961354985 2421505613158 :=
  .step 925037 (.zero _ _) row34_1211 (by decide +kernel)

private theorem row34_1213 : Good 34 4 4 798961276338 3063708731395 :=
  .step 934456 (.zero _ _) row34_1212 (by decide +kernel)

private theorem row34_1214 : Good 34 4 5 756663008679 3634530903322 :=
  .step 941513 (.zero _ _) row34_1213 (by decide +kernel)

private theorem row34_1215 : Good 34 4 6 716834560529 4139794594249 :=
  .step 947266 (.zero _ _) row34_1214 (by decide +kernel)

private theorem row34_1216 : Good 34 4 7 679282528980 4584836208685 :=
  .step 952058 (.zero _ _) row34_1215 (by decide +kernel)

private theorem row34_1217 : Good 34 4 8 677177648836 5246149394891 :=
  .step 956094 row34_1209 row34_1216 (by decide +kernel)

private theorem row34_1218 : Good 34 4 9 673542061947 5888849513035 :=
  .step 959701 row34_1201 row34_1217 (by decide +kernel)

private theorem row34_1219 : Good 34 4 10 668507401308 6509951846040 :=
  .step 962910 row34_1192 row34_1218 (by decide +kernel)

private theorem row34_1220 : Good 34 4 11 662228793647 7107197181540 :=
  .step 965853 row34_1182 row34_1219 (by decide +kernel)

private theorem row34_1221 : Good 34 4 12 654852084998 7678781124683 :=
  .step 968480 row34_1171 row34_1220 (by decide +kernel)

private theorem row34_1222 : Good 34 4 13 646505500057 8223208209453 :=
  .step 970892 row34_1159 row34_1221 (by decide +kernel)

private theorem row34_1223 : Good 34 4 14 637314034801 8739414863435 :=
  .step 973121 row34_1146 row34_1222 (by decide +kernel)

private theorem row34_1224 : Good 34 4 15 629713952983 9261537781644 :=
  .step 975231 row34_1132 row34_1223 (by decide +kernel)

private theorem row34_1225 : Good 34 4 16 623443752076 9790044051704 :=
  .step 977165 row34_1115 row34_1224 (by decide +kernel)

private theorem row34_1226 : Good 34 4 17 618281360960 10325068573333 :=
  .step 979014 row34_1092 row34_1225 (by decide +kernel)

private theorem row34_1227 : Good 34 4 18 613118330854 10849897551449 :=
  .step 980755 row34_1090 row34_1226 (by decide +kernel)

private theorem row34_1228 : Good 34 4 19 609100039833 11386298570559 :=
  .step 982370 row34_1063 row34_1227 (by decide +kernel)

private theorem row34_1229 : Good 34 4 20 605159384477 11916307224551 :=
  .step 983930 row34_1035 row34_1228 (by decide +kernel)

private theorem row34_1230 : Good 34 4 21 602341922463 12462113105915 :=
  .step 985412 row34_994 row34_1229 (by decide +kernel)

private theorem row34_1231 : Good 34 4 22 599535028814 13002570368032 :=
  .step 986825 row34_990 row34_1230 (by decide +kernel)

private theorem row34_1232 : Good 34 4 23 596718447469 13537243082356 :=
  .step 988149 row34_991 row34_1231 (by decide +kernel)

private theorem row34_1233 : Good 34 4 24 594943940589 14091342796473 :=
  .step 989441 row34_918 row34_1232 (by decide +kernel)

private theorem row34_1234 : Good 34 4 25 593050327668 14638953576228 :=
  .step 990680 row34_919 row34_1233 (by decide +kernel)

private theorem row34_1235 : Good 34 4 26 591258588263 15185467843355 :=
  .step 991869 row34_887 row34_1234 (by decide +kernel)

private theorem row34_1236 : Good 34 4 27 589332856754 15724825791859 :=
  .step 993014 row34_888 row34_1235 (by decide +kernel)

private theorem row34_1237 : Good 34 4 28 587260879550 16256286892741 :=
  .step 994116 row34_889 row34_1236 (by decide +kernel)

private theorem row34_1238 : Good 34 4 29 585851156504 16802862101598 :=
  .step 995180 row34_779 row34_1237 (by decide +kernel)

private theorem row34_1239 : Good 34 4 30 584220082282 17340030906625 :=
  .step 996207 row34_780 row34_1238 (by decide +kernel)

private theorem row34_1240 : Good 34 4 31 582362743097 17866981105906 :=
  .step 997201 row34_781 row34_1239 (by decide +kernel)

private theorem row34_1241 : Good 34 4 32 580275684119 18382926397978 :=
  .step 998163 row34_782 row34_1240 (by decide +kernel)

private theorem row34_1242 : Good 34 4 33 577956810025 18887110356335 :=
  .step 999095 row34_783 row34_1241 (by decide +kernel)

private theorem row34_1243 : Good 34 1 26 250518746973 6403583224618 :=
  .step 991783 (.zero _ _) row34_427 (by decide +kernel)

private theorem row34_1244 : Good 34 1 27 237908110283 6318829032680 :=
  .step 992930 (.zero _ _) row34_1243 (by decide +kernel)

private theorem row34_1245 : Good 34 1 28 225944923746 6226808729747 :=
  .step 994036 (.zero _ _) row34_1244 (by decide +kernel)

private theorem row34_1246 : Good 34 2 26 467292923049 11978992332292 :=
  .step 991805 row34_1243 row34_790 (by decide +kernel)

private theorem row34_1247 : Good 34 2 27 455746360275 12137567475156 :=
  .step 992951 row34_1244 row34_1246 (by decide +kernel)

private theorem row34_1248 : Good 34 2 28 444191037853 12272974461608 :=
  .step 994056 row34_1245 row34_1247 (by decide +kernel)

private theorem row34_1249 : Good 34 3 26 552866037186 14189397714212 :=
  .step 991826 row34_1246 row34_919 (by decide +kernel)

private theorem row34_1250 : Good 34 3 27 547977413958 14611038743074 :=
  .step 992972 row34_1247 row34_1249 (by decide +kernel)

private theorem row34_1251 : Good 34 3 28 542758725417 15013807213283 :=
  .step 994076 row34_1248 row34_1250 (by decide +kernel)

private theorem row34_1252 : Good 34 1 25 263656602633 6476154633491 :=
  .step 990522 (.zero _ _) row34_891 (by decide +kernel)

private theorem row34_1253 : Good 34 2 25 464992047228 11452533039863 :=
  .step 990567 row34_1252 row34_897 (by decide +kernel)

private theorem row34_1254 : Good 34 3 24 540395448867 12784293168460 :=
  .step 989371 row34_897 row34_991 (by decide +kernel)

private theorem row34_1255 : Good 34 3 25 536591351562 13230089334921 :=
  .step 990612 row34_1253 row34_1254 (by decide +kernel)

private theorem row34_1256 : Good 34 1 23 292244697526 6595262583339 :=
  .step 987904 (.zero _ _) row34_898 (by decide +kernel)

private theorem row34_1257 : Good 34 2 23 471041155234 10658547052616 :=
  .step 987978 row34_1256 row34_923 (by decide +kernel)

private theorem row34_1258 : Good 34 1 22 307661853692 6636519627322 :=
  .step 986491 (.zero _ _) row34_924 (by decide +kernel)

private theorem row34_1259 : Good 34 2 22 464558082553 10045200197214 :=
  .step 986594 row34_1258 row34_993 (by decide +kernel)

private theorem row34_1260 : Good 34 3 22 545284997178 11810550994905 :=
  .step 986697 row34_1259 row34_994 (by decide +kernel)

private theorem row34_1261 : Good 34 3 23 541530182109 12269774809820 :=
  .step 988051 row34_1257 row34_1260 (by decide +kernel)

private theorem row34_1262 : Good 34 1 22 307579461773 6634726113832 :=
  .step 986465 (.zero _ _) row34_992 (by decide +kernel)

private theorem row34_1263 : Good 34 1 21 323897351162 6664095440364 :=
  .step 985008 (.zero _ _) row34_930 (by decide +kernel)

private theorem row34_1264 : Good 34 2 21 472923081440 9754654487378 :=
  .step 985143 row34_1263 row34_931 (by decide +kernel)

private theorem row34_1265 : Good 34 2 22 464549044394 10045002824483 :=
  .step 986568 row34_1262 row34_1264 (by decide +kernel)

private theorem row34_1266 : Good 34 1 21 323796939535 6662013562855 :=
  .step 984981 (.zero _ _) row34_995 (by decide +kernel)

private theorem row34_1267 : Good 34 2 21 456162127269 9405538772992 :=
  .step 985116 row34_1266 row34_996 (by decide +kernel)

private theorem row34_1268 : Good 34 1 20 340982891515 6676221734636 :=
  .step 983447 (.zero _ _) row34_932 (by decide +kernel)

private theorem row34_1269 : Good 34 1 19 359094625197 6673714352261 :=
  .step 981861 (.zero _ _) row34_933 (by decide +kernel)

private theorem row34_1270 : Good 34 2 19 469761880541 8749322428575 :=
  .step 982042 row34_1269 row34_934 (by decide +kernel)

private theorem row34_1271 : Good 34 2 20 463221144482 9089271247985 :=
  .step 983619 row34_1268 row34_1270 (by decide +kernel)

private theorem row34_1272 : Good 34 3 20 530499117200 10425547623667 :=
  .step 983760 row34_1271 row34_1063 (by decide +kernel)

private theorem row34_1273 : Good 34 3 21 526729448806 10877100988595 :=
  .step 985251 row34_1267 row34_1272 (by decide +kernel)

private theorem row34_1274 : Good 34 3 22 523580555567 11334793187262 :=
  .step 986671 row34_1265 row34_1273 (by decide +kernel)

private theorem row34_1275 : Good 34 1 19 358751730003 6667310837800 :=
  .step 981771 (.zero _ _) row34_999 (by decide +kernel)

private theorem row34_1276 : Good 34 2 19 432648994010 8051627952383 :=
  .step 981982 row34_1275 row34_1005 (by decide +kernel)

private theorem row34_1277 : Good 34 3 19 512623035519 9557428211302 :=
  .step 982161 row34_1276 row34_1090 (by decide +kernel)

private theorem row34_1278 : Good 34 1 18 376740588006 6627264236086 :=
  .step 980026 (.zero _ _) row34_1036 (by decide +kernel)

private theorem row34_1279 : Good 34 2 18 397811676515 7000683972320 :=
  .step 980250 row34_1278 row34_1066 (by decide +kernel)

private theorem row34_1280 : Good 34 2 16 420103862343 6556602246916 :=
  .step 976558 (.zero _ _) row34_1068 (by decide +kernel)

private theorem row34_1281 : Good 34 2 17 398658841498 6617198111089 :=
  .step 978411 (.zero _ _) row34_1280 (by decide +kernel)

private theorem row34_1282 : Good 34 2 15 442329353565 6465357515317 :=
  .step 974467 (.zero _ _) row34_1069 (by decide +kernel)

private theorem row34_1283 : Good 34 3 14 515507818557 7036732666165 :=
  .step 972795 row34_1096 row34_1112 (by decide +kernel)

private theorem row34_1284 : Good 34 3 15 511759476931 7495835229687 :=
  .step 974889 row34_1282 row34_1283 (by decide +kernel)

private theorem row34_1285 : Good 34 3 16 507073784095 7932603295495 :=
  .step 976881 row34_1280 row34_1284 (by decide +kernel)

private theorem row34_1286 : Good 34 3 17 501541157857 8345826155645 :=
  .step 978714 row34_1281 row34_1285 (by decide +kernel)

private theorem row34_1287 : Good 34 3 18 496256647670 8752580447771 :=
  .step 980472 row34_1279 row34_1286 (by decide +kernel)

private theorem row34_1288 : Good 34 2 16 419707553326 6550381452712 :=
  .step 976486 (.zero _ _) row34_1282 (by decide +kernel)

private theorem row34_1289 : Good 34 3 16 485352082359 7588087154269 :=
  .step 976810 row34_1288 row34_1132 (by decide +kernel)

private theorem row34_1290 : Good 34 2 15 440882185848 6444153756260 :=
  .step 974350 (.zero _ _) row34_1117 (by decide +kernel)

private theorem row34_1291 : Good 34 3 1 942477361965 895708824354 :=
  .step 862340 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1292 : Good 34 3 2 890758914955 1698888754116 :=
  .step 906486 (.zero _ _) row34_1291 (by decide +kernel)

private theorem row34_1293 : Good 34 3 3 842684455745 2417442601398 :=
  .step 922565 (.zero _ _) row34_1292 (by decide +kernel)

private theorem row34_1294 : Good 34 3 4 797672751751 3058362745235 :=
  .step 932708 (.zero _ _) row34_1293 (by decide +kernel)

private theorem row34_1295 : Good 34 3 5 755385105898 3627989716923 :=
  .step 940159 (.zero _ _) row34_1294 (by decide +kernel)

private theorem row34_1296 : Good 34 3 6 715580053017 4132152576064 :=
  .step 946164 (.zero _ _) row34_1295 (by decide +kernel)

private theorem row34_1297 : Good 34 3 7 678055755907 4576166515922 :=
  .step 951041 (.zero _ _) row34_1296 (by decide +kernel)

private theorem row34_1298 : Good 34 3 8 642648947063 4964976130068 :=
  .step 955286 (.zero _ _) row34_1297 (by decide +kernel)

private theorem row34_1299 : Good 34 3 9 609213820364 5303128920903 :=
  .step 958988 (.zero _ _) row34_1298 (by decide +kernel)

private theorem row34_1300 : Good 34 3 10 577620815516 5594830393571 :=
  .step 962273 (.zero _ _) row34_1299 (by decide +kernel)

private theorem row34_1301 : Good 34 3 11 547753026625 5843971167567 :=
  .step 965224 (.zero _ _) row34_1300 (by decide +kernel)

private theorem row34_1302 : Good 34 3 12 519504084832 6054153746053 :=
  .step 967906 (.zero _ _) row34_1301 (by decide +kernel)

private theorem row34_1303 : Good 34 3 13 492777506952 6228727933341 :=
  .step 970407 (.zero _ _) row34_1302 (by decide +kernel)

private theorem row34_1304 : Good 34 3 14 467481917632 6370766918532 :=
  .step 972672 (.zero _ _) row34_1303 (by decide +kernel)

private theorem row34_1305 : Good 34 3 15 466119277064 6817792641262 :=
  .step 974775 row34_1290 row34_1304 (by decide +kernel)

private theorem row34_1306 : Good 34 3 14 467251217960 6367575673494 :=
  .step 972589 (.zero _ _) row34_1159 (by decide +kernel)

private theorem row34_1307 : Good 34 3 13 492402485233 6223914650057 :=
  .step 970274 (.zero _ _) row34_1171 (by decide +kernel)

private theorem row34_1308 : Good 34 3 1 941805464513 894951603213 :=
  .step 851776 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1309 : Good 34 3 2 890030499233 1697369487736 :=
  .step 904756 (.zero _ _) row34_1308 (by decide +kernel)

private theorem row34_1310 : Good 34 3 3 841948216993 2415198224692 :=
  .step 921609 (.zero _ _) row34_1309 (by decide +kernel)

private theorem row34_1311 : Good 34 3 4 796945558252 3055443344796 :=
  .step 932045 (.zero _ _) row34_1310 (by decide +kernel)

private theorem row34_1312 : Good 34 3 5 754674791610 3624449626743 :=
  .step 939650 (.zero _ _) row34_1311 (by decide +kernel)

private theorem row34_1313 : Good 34 3 6 714890757986 4128046976329 :=
  .step 945752 (.zero _ _) row34_1312 (by decide +kernel)

private theorem row34_1314 : Good 34 3 7 677389604164 4571549419275 :=
  .step 950693 (.zero _ _) row34_1313 (by decide +kernel)

private theorem row34_1315 : Good 34 3 8 642007084255 4959900115203 :=
  .step 954987 (.zero _ _) row34_1314 (by decide +kernel)

private theorem row34_1316 : Good 34 3 9 608596665770 5297643814546 :=
  .step 958725 (.zero _ _) row34_1315 (by decide +kernel)

private theorem row34_1317 : Good 34 3 10 577028325007 5588982970840 :=
  .step 962037 (.zero _ _) row34_1316 (by decide +kernel)

private theorem row34_1318 : Good 34 3 11 547184956984 5837806166114 :=
  .step 965012 (.zero _ _) row34_1317 (by decide +kernel)

private theorem row34_1319 : Good 34 3 12 518959946451 6047712488413 :=
  .step 967712 (.zero _ _) row34_1318 (by decide +kernel)

private theorem row34_1320 : Good 34 3 11 546581400389 5831296331416 :=
  .step 964851 (.zero _ _) row34_1192 (by decide +kernel)

private theorem row34_1321 : Good 34 3 1 940610594357 893695846444 :=
  .step 833580 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1322 : Good 34 3 2 888801365271 1694900009076 :=
  .step 902909 (.zero _ _) row34_1321 (by decide +kernel)

private theorem row34_1323 : Good 34 3 3 840736691925 2411598229646 :=
  .step 920620 (.zero _ _) row34_1322 (by decide +kernel)

private theorem row34_1324 : Good 34 3 4 795767780901 3050805990154 :=
  .step 931366 (.zero _ _) row34_1323 (by decide +kernel)

private theorem row34_1325 : Good 34 3 5 753537439241 3618869266665 :=
  .step 939132 (.zero _ _) row34_1324 (by decide +kernel)

private theorem row34_1326 : Good 34 3 6 713796724671 4121615577402 :=
  .step 945334 (.zero _ _) row34_1325 (by decide +kernel)

private theorem row34_1327 : Good 34 3 7 676339856957 4564355224617 :=
  .step 950342 (.zero _ _) row34_1326 (by decide +kernel)

private theorem row34_1328 : Good 34 3 8 641001542608 4952026338411 :=
  .step 954684 (.zero _ _) row34_1327 (by decide +kernel)

private theorem row34_1329 : Good 34 3 9 607634677168 5289168957405 :=
  .step 958459 (.zero _ _) row34_1328 (by decide +kernel)

private theorem row34_1330 : Good 34 3 10 576108871834 5579980520460 :=
  .step 961800 (.zero _ _) row34_1329 (by decide +kernel)

private theorem row34_1331 : Good 34 3 1 939317461006 892405865362 :=
  .step 814695 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1332 : Good 34 3 2 887526775458 1692408206620 :=
  .step 901937 (.zero _ _) row34_1331 (by decide +kernel)

private theorem row34_1333 : Good 34 3 3 839505915097 2408008222609 :=
  .step 920111 (.zero _ _) row34_1332 (by decide +kernel)

private theorem row34_1334 : Good 34 3 4 794587086241 3046221964302 :=
  .step 931021 (.zero _ _) row34_1333 (by decide +kernel)

private theorem row34_1335 : Good 34 3 5 752408259854 3613391207850 :=
  .step 938870 (.zero _ _) row34_1334 (by decide +kernel)

private theorem row34_1336 : Good 34 3 6 712714488354 4115313476097 :=
  .step 945017 (.zero _ _) row34_1335 (by decide +kernel)

private theorem row34_1337 : Good 34 3 7 675307810221 4557339642225 :=
  .step 950165 (.zero _ _) row34_1336 (by decide +kernel)

private theorem row34_1338 : Good 34 3 8 640018059519 4944380042662 :=
  .step 954531 (.zero _ _) row34_1337 (by decide +kernel)

private theorem row34_1339 : Good 34 3 9 606697972653 5280969128845 :=
  .step 958325 (.zero _ _) row34_1338 (by decide +kernel)

private theorem row34_1340 : Good 34 4 1 943456126647 896931829248 :=
  .step 878178 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1341 : Good 34 4 2 891893742352 1701396897486 :=
  .step 910388 (.zero _ _) row34_1340 (by decide +kernel)

private theorem row34_1342 : Good 34 4 3 843869135405 2421202721372 :=
  .step 924821 (.zero _ _) row34_1341 (by decide +kernel)

private theorem row34_1343 : Good 34 4 4 798866907321 3063307547795 :=
  .step 934301 (.zero _ _) row34_1342 (by decide +kernel)

private theorem row34_1344 : Good 34 4 5 756568530005 3634037647124 :=
  .step 941393 (.zero _ _) row34_1343 (by decide +kernel)

private theorem row34_1345 : Good 34 4 6 716741151443 4139216041891 :=
  .step 947168 (.zero _ _) row34_1344 (by decide +kernel)

private theorem row34_1346 : Good 34 4 7 679190873714 4584179090552 :=
  .step 951974 (.zero _ _) row34_1345 (by decide +kernel)

private theorem row34_1347 : Good 34 4 8 643750670222 4973829997240 :=
  .step 956022 (.zero _ _) row34_1346 (by decide +kernel)

private theorem row34_1348 : Good 34 4 9 641824163741 5599370862653 :=
  .step 959637 row34_1339 row34_1347 (by decide +kernel)

private theorem row34_1349 : Good 34 4 10 638418204019 6205791950402 :=
  .step 962853 row34_1330 row34_1348 (by decide +kernel)

private theorem row34_1350 : Good 34 4 11 633671927351 6790434174920 :=
  .step 965749 row34_1320 row34_1349 (by decide +kernel)

private theorem row34_1351 : Good 34 4 12 627759007832 7351556666851 :=
  .step 968433 row34_1319 row34_1350 (by decide +kernel)

private theorem row34_1352 : Good 34 4 13 620798412181 7887351368747 :=
  .step 970848 row34_1307 row34_1351 (by decide +kernel)

private theorem row34_1353 : Good 34 4 14 612919558670 8396595793291 :=
  .step 973080 row34_1306 row34_1352 (by decide +kernel)

private theorem row34_1354 : Good 34 4 15 605402390109 8895827793375 :=
  .step 975193 row34_1305 row34_1353 (by decide +kernel)

private theorem row34_1355 : Good 34 4 16 599266564710 9402398459238 :=
  .step 977130 row34_1289 row34_1354 (by decide +kernel)

private theorem row34_1356 : Good 34 4 17 594280737112 9916436851356 :=
  .step 978981 row34_1286 row34_1355 (by decide +kernel)

private theorem row34_1357 : Good 34 4 18 589287951979 10420512006459 :=
  .step 980692 row34_1287 row34_1356 (by decide +kernel)

private theorem row34_1358 : Good 34 4 19 585389298445 10935498529712 :=
  .step 982340 row34_1277 row34_1357 (by decide +kernel)

private theorem row34_1359 : Good 34 4 20 582602165479 11464997950757 :=
  .step 983902 row34_1272 row34_1358 (by decide +kernel)

private theorem row34_1360 : Good 34 4 21 579769198717 11988015323352 :=
  .step 985386 row34_1273 row34_1359 (by decide +kernel)

private theorem row34_1361 : Good 34 4 22 576924017713 12505150872524 :=
  .step 986774 row34_1274 row34_1360 (by decide +kernel)

private theorem row34_1362 : Good 34 4 23 575134133804 13040892294928 :=
  .step 988125 row34_1261 row34_1361 (by decide +kernel)

private theorem row34_1363 : Good 34 4 24 573379561012 13573933857982 :=
  .step 989418 row34_1254 row34_1362 (by decide +kernel)

private theorem row34_1364 : Good 34 4 25 571523678000 14100970473148 :=
  .step 990657 row34_1255 row34_1363 (by decide +kernel)

private theorem row34_1365 : Good 34 4 26 570583514960 14648122352240 :=
  .step 991848 row34_1249 row34_1364 (by decide +kernel)

private theorem row34_1366 : Good 34 4 27 569445635444 15188092644369 :=
  .step 992993 row34_1250 row34_1365 (by decide +kernel)

private theorem row34_1367 : Good 34 4 28 568103763652 15720119260250 :=
  .step 994096 row34_1251 row34_1366 (by decide +kernel)

private theorem row34_1368 : Good 34 1 25 263598896951 6474720241447 :=
  .step 990500 (.zero _ _) row34_895 (by decide +kernel)

private theorem row34_1369 : Good 34 2 24 475682612641 11241539080091 :=
  .step 989300 row34_895 row34_921 (by decide +kernel)

private theorem row34_1370 : Good 34 2 25 464982314099 11452290740548 :=
  .step 990545 row34_1368 row34_1369 (by decide +kernel)

private theorem row34_1371 : Good 34 1 24 277544671501 6540319071111 :=
  .step 989230 (.zero _ _) row34_920 (by decide +kernel)

private theorem row34_1372 : Good 34 2 24 461266760756 10897275171778 :=
  .step 989277 row34_1371 row34_1257 (by decide +kernel)

private theorem row34_1373 : Good 34 3 24 537475981108 12714427988857 :=
  .step 989347 row34_1372 row34_1261 (by decide +kernel)

private theorem row34_1374 : Good 34 3 25 533818602622 13160968142825 :=
  .step 990590 row34_1370 row34_1373 (by decide +kernel)

private theorem row34_1375 : Good 34 1 23 292099203034 6591946231278 :=
  .step 987855 (.zero _ _) row34_1258 (by decide +kernel)

private theorem row34_1376 : Good 34 2 23 455826527297 10310868475361 :=
  .step 987929 row34_1375 row34_1265 (by decide +kernel)

private theorem row34_1377 : Good 34 3 23 520153877922 11779904542385 :=
  .step 988027 row34_1376 row34_1274 (by decide +kernel)

private theorem row34_1378 : Good 34 1 22 307491122986 6632804849004 :=
  .step 986439 (.zero _ _) row34_1263 (by decide +kernel)

private theorem row34_1379 : Good 34 2 22 448632314802 9697615641715 :=
  .step 986543 row34_1378 row34_1267 (by decide +kernel)

private theorem row34_1380 : Good 34 3 22 522774417390 11317141227835 :=
  .step 986646 row34_1379 row34_1273 (by decide +kernel)

private theorem row34_1381 : Good 34 1 20 340852545611 6673654002031 :=
  .step 983419 (.zero _ _) row34_1269 (by decide +kernel)

private theorem row34_1382 : Good 34 2 20 445611233924 8740481329910 :=
  .step 983590 row34_1381 row34_1001 (by decide +kernel)

private theorem row34_1383 : Good 34 3 20 509219850577 10002190784520 :=
  .step 983732 row34_1382 row34_1277 (by decide +kernel)

private theorem row34_1384 : Good 34 3 21 506529195143 10455101807433 :=
  .step 985224 row34_1267 row34_1383 (by decide +kernel)

private theorem row34_1385 : Good 34 1 19 358182056538 6656695034715 :=
  .step 981710 (.zero _ _) row34_1064 (by decide +kernel)

private theorem row34_1386 : Good 34 2 19 395795570713 7360520358833 :=
  .step 981922 row34_1385 row34_1279 (by decide +kernel)

private theorem row34_1387 : Good 34 2 18 378487044716 6658080102519 :=
  .step 980218 (.zero _ _) row34_1091 (by decide +kernel)

private theorem row34_1388 : Good 34 3 18 495271957926 8734989852171 :=
  .step 980440 row34_1387 row34_1286 (by decide +kernel)

private theorem row34_1389 : Good 34 3 19 490212105386 9134569149292 :=
  .step 982102 row34_1386 row34_1388 (by decide +kernel)

private theorem row34_1390 : Good 34 2 17 398486662393 6614322892090 :=
  .step 978377 (.zero _ _) row34_1094 (by decide +kernel)

private theorem row34_1391 : Good 34 3 17 480919024200 7998296017778 :=
  .step 978680 row34_1390 row34_1289 (by decide +kernel)

private theorem row34_1392 : Good 34 4 17 593228428584 9898542963040 :=
  .step 978948 row34_1391 row34_1355 (by decide +kernel)

private theorem row34_1393 : Good 34 4 18 588238937878 10401632482420 :=
  .step 980661 row34_1388 row34_1392 (by decide +kernel)

private theorem row34_1394 : Good 34 4 19 583253818835 10894951814240 :=
  .step 982310 row34_1389 row34_1393 (by decide +kernel)

private theorem row34_1395 : Good 34 4 20 579494529233 11402888376349 :=
  .step 983874 row34_1383 row34_1394 (by decide +kernel)

private theorem row34_1396 : Good 34 4 21 575794706985 11904630749914 :=
  .step 985332 row34_1384 row34_1395 (by decide +kernel)

private theorem row34_1397 : Good 34 4 22 573109892299 12421331177272 :=
  .step 986748 row34_1380 row34_1396 (by decide +kernel)

private theorem row34_1398 : Good 34 4 23 570431818500 12932863598312 :=
  .step 988101 row34_1377 row34_1397 (by decide +kernel)

private theorem row34_1399 : Good 34 4 24 568767254987 13463371182682 :=
  .step 989394 row34_1373 row34_1398 (by decide +kernel)

private theorem row34_1400 : Good 34 4 25 567004136342 13988121341845 :=
  .step 990635 row34_1374 row34_1399 (by decide +kernel)

private theorem row34_1401 : Good 34 3 23 519388429051 11762380502756 :=
  .step 988002 row34_1376 row34_1380 (by decide +kernel)

private theorem row34_1402 : Good 34 1 21 323686517761 6659726271544 :=
  .step 984954 (.zero _ _) row34_1268 (by decide +kernel)

private theorem row34_1403 : Good 34 2 21 439427401344 9057424512264 :=
  .step 985089 row34_1402 row34_1382 (by decide +kernel)

private theorem row34_1404 : Good 34 1 19 358937820538 6670784396099 :=
  .step 981801 (.zero _ _) row34_936 (by decide +kernel)

private theorem row34_1405 : Good 34 1 20 340703196257 6670714817939 :=
  .step 983390 (.zero _ _) row34_1404 (by decide +kernel)

private theorem row34_1406 : Good 34 2 20 427978773491 8391687472468 :=
  .step 983562 row34_1405 row34_1276 (by decide +kernel)

private theorem row34_1407 : Good 34 1 19 358516377578 6662922345054 :=
  .step 981740 (.zero _ _) row34_1002 (by decide +kernel)

private theorem row34_1408 : Good 34 2 19 414204642701 7705546938659 :=
  .step 981952 row34_1407 row34_1065 (by decide +kernel)

private theorem row34_1409 : Good 34 3 19 511684773258 9539713458309 :=
  .step 982132 row34_1408 row34_1090 (by decide +kernel)

private theorem row34_1410 : Good 34 3 20 507433660949 9966684163907 :=
  .step 983704 row34_1406 row34_1409 (by decide +kernel)

private theorem row34_1411 : Good 34 3 21 503984847827 10401980018133 :=
  .step 985197 row34_1403 row34_1410 (by decide +kernel)

private theorem row34_1412 : Good 34 3 22 501181588952 10844568858862 :=
  .step 986620 row34_1379 row34_1411 (by decide +kernel)

private theorem row34_1413 : Good 34 1 20 340302161171 6662834640033 :=
  .step 983333 (.zero _ _) row34_1407 (by decide +kernel)

private theorem row34_1414 : Good 34 2 20 410450693298 8045365370554 :=
  .step 983505 row34_1413 row34_1408 (by decide +kernel)

private theorem row34_1415 : Good 34 3 20 486161210464 9544161135154 :=
  .step 983675 row34_1414 row34_1389 (by decide +kernel)

private theorem row34_1416 : Good 34 1 18 376739961019 6627253199920 :=
  .step 979994 (.zero _ _) row34_1036 (by decide +kernel)

private theorem row34_1417 : Good 34 1 19 357569317080 6645294055300 :=
  .step 981680 (.zero _ _) row34_1416 (by decide +kernel)

private theorem row34_1418 : Good 34 2 19 377422850414 7016535628346 :=
  .step 981891 row34_1417 row34_1387 (by decide +kernel)

private theorem row34_1419 : Good 34 2 18 378343497610 6655537724523 :=
  .step 980186 (.zero _ _) row34_1281 (by decide +kernel)

private theorem row34_1420 : Good 34 3 18 475692983678 8385600073580 :=
  .step 980409 row34_1419 row34_1391 (by decide +kernel)

private theorem row34_1421 : Good 34 3 19 470694342151 8766873611810 :=
  .step 982072 row34_1418 row34_1420 (by decide +kernel)

private theorem row34_1422 : Good 34 2 18 378179463436 6652635677694 :=
  .step 980154 (.zero _ _) row34_1390 (by decide +kernel)

private theorem row34_1423 : Good 34 2 16 419434327907 6546100402615 :=
  .step 976450 (.zero _ _) row34_1097 (by decide +kernel)

private theorem row34_1424 : Good 34 2 17 398021366390 6606566984722 :=
  .step 978309 (.zero _ _) row34_1423 (by decide +kernel)

private theorem row34_1425 : Good 34 2 16 419045292507 6540012435124 :=
  .step 976377 (.zero _ _) row34_1116 (by decide +kernel)

private theorem row34_1426 : Good 34 3 16 463712388240 7245457551275 :=
  .step 976738 row34_1425 row34_1305 (by decide +kernel)

private theorem row34_1427 : Good 34 3 17 460359718782 7652381926854 :=
  .step 978613 row34_1424 row34_1426 (by decide +kernel)

private theorem row34_1428 : Good 34 3 18 456172651331 8037786313258 :=
  .step 980377 row34_1422 row34_1427 (by decide +kernel)

private theorem row34_1429 : Good 34 2 16 418331219917 6528852354753 :=
  .step 976341 (.zero _ _) row34_1290 (by decide +kernel)

private theorem row34_1430 : Good 34 3 15 443313262828 6479859147925 :=
  .step 974698 (.zero _ _) row34_1306 (by decide +kernel)

private theorem row34_1431 : Good 34 3 16 442035888427 6902787345291 :=
  .step 976702 row34_1429 row34_1430 (by decide +kernel)

private theorem row34_1432 : Good 34 3 14 467123089498 6365806923806 :=
  .step 972548 (.zero _ _) row34_1307 (by decide +kernel)

private theorem row34_1433 : Good 34 3 15 443190813339 6478047650527 :=
  .step 974660 (.zero _ _) row34_1432 (by decide +kernel)

private theorem row34_1434 : Good 34 3 12 518791487564 6045726097030 :=
  .step 967663 (.zero _ _) row34_1182 (by decide +kernel)

private theorem row34_1435 : Good 34 3 13 492095751111 6219992361972 :=
  .step 970184 (.zero _ _) row34_1434 (by decide +kernel)

private theorem row34_1436 : Good 34 3 14 466830057218 6361770323433 :=
  .step 972465 (.zero _ _) row34_1435 (by decide +kernel)

private theorem row34_1437 : Good 34 3 1 941317856583 894428339280 :=
  .step 844261 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1438 : Good 34 3 2 889520571859 1696333712455 :=
  .step 903848 (.zero _ _) row34_1437 (by decide +kernel)

private theorem row34_1439 : Good 34 3 3 841441655948 2413681803623 :=
  .step 921119 (.zero _ _) row34_1438 (by decide +kernel)

private theorem row34_1440 : Good 34 3 4 796450675302 3053483862753 :=
  .step 931708 (.zero _ _) row34_1439 (by decide +kernel)

private theorem row34_1441 : Good 34 3 5 754195171013 3622085793865 :=
  .step 939392 (.zero _ _) row34_1440 (by decide +kernel)

private theorem row34_1442 : Good 34 3 6 714428136513 4125317166842 :=
  .step 945544 (.zero _ _) row34_1441 (by decide +kernel)

private theorem row34_1443 : Good 34 3 7 676944712646 4568490615679 :=
  .step 950518 (.zero _ _) row34_1442 (by decide +kernel)

private theorem row34_1444 : Good 34 3 8 641580131362 4956547456964 :=
  .step 954836 (.zero _ _) row34_1443 (by decide +kernel)

private theorem row34_1445 : Good 34 3 9 608187540407 5294030466367 :=
  .step 958592 (.zero _ _) row34_1444 (by decide +kernel)

private theorem row34_1446 : Good 34 3 10 576636752095 5585140361538 :=
  .step 961919 (.zero _ _) row34_1445 (by decide +kernel)

private theorem row34_1447 : Good 34 3 11 546810499781 5833763342076 :=
  .step 964905 (.zero _ _) row34_1446 (by decide +kernel)

private theorem row34_1448 : Good 34 3 12 518602095272 6043496499613 :=
  .step 967614 (.zero _ _) row34_1447 (by decide +kernel)

private theorem row34_1449 : Good 34 3 13 491913782206 6217670641642 :=
  .step 970095 (.zero _ _) row34_1448 (by decide +kernel)

private theorem row34_1450 : Good 34 3 12 518383460188 6040926844369 :=
  .step 967565 (.zero _ _) row34_1320 (by decide +kernel)

private theorem row34_1451 : Good 34 3 10 575217073265 5571298729914 :=
  .step 961681 (.zero _ _) row34_1339 (by decide +kernel)

private theorem row34_1452 : Good 34 3 11 545457965201 5819246615008 :=
  .step 964690 (.zero _ _) row34_1451 (by decide +kernel)

private theorem row34_1453 : Good 34 3 9 605674636014 5272039461307 :=
  .step 958258 (.zero _ _) row34_1209 (by decide +kernel)

private theorem row34_1454 : Good 34 3 10 574244977284 5561862400529 :=
  .step 961621 (.zero _ _) row34_1453 (by decide +kernel)

private theorem row34_1455 : Good 34 4 1 943221830661 896621769192 :=
  .step 874337 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1456 : Good 34 4 2 891612604430 1700755021320 :=
  .step 909275 (.zero _ _) row34_1455 (by decide +kernel)

private theorem row34_1457 : Good 34 4 3 843570794829 2420234126444 :=
  .step 924163 (.zero _ _) row34_1456 (by decide +kernel)

private theorem row34_1458 : Good 34 4 4 798563134307 3062027660518 :=
  .step 933833 (.zero _ _) row34_1457 (by decide +kernel)

private theorem row34_1459 : Good 34 4 5 756265309641 3632466100192 :=
  .step 941028 (.zero _ _) row34_1458 (by decide +kernel)

private theorem row34_1460 : Good 34 4 6 716442023527 4137374695856 :=
  .step 946870 (.zero _ _) row34_1459 (by decide +kernel)

private theorem row34_1461 : Good 34 4 7 678898036858 4582090770535 :=
  .step 951723 (.zero _ _) row34_1460 (by decide +kernel)

private theorem row34_1462 : Good 34 4 8 643465420434 4971516939525 :=
  .step 955803 (.zero _ _) row34_1461 (by decide +kernel)

private theorem row34_1463 : Good 34 4 9 610002898681 5310223311373 :=
  .step 959444 (.zero _ _) row34_1462 (by decide +kernel)

private theorem row34_1464 : Good 34 4 10 608149284576 5901030288717 :=
  .step 962680 row34_1454 row34_1463 (by decide +kernel)

private theorem row34_1465 : Good 34 4 11 604908797955 6472540587422 :=
  .step 965593 row34_1452 row34_1464 (by decide +kernel)

private theorem row34_1466 : Good 34 4 12 600448156472 7022802440971 :=
  .step 968290 row34_1450 row34_1465 (by decide +kernel)

private theorem row34_1467 : Good 34 4 13 594866152836 7549599167388 :=
  .step 970717 row34_1449 row34_1466 (by decide +kernel)

private theorem row34_1468 : Good 34 4 14 588295549923 8051546192701 :=
  .step 972958 row34_1436 row34_1467 (by decide +kernel)

private theorem row34_1469 : Good 34 4 15 580864387760 8527685723988 :=
  .step 975080 row34_1433 row34_1468 (by decide +kernel)

private theorem row34_1470 : Good 34 4 16 573768063155 8994579045120 :=
  .step 977023 row34_1431 row34_1469 (by decide +kernel)

private theorem row34_1471 : Good 34 4 17 567981550850 9469712124460 :=
  .step 978881 row34_1427 row34_1470 (by decide +kernel)

private theorem row34_1472 : Good 34 4 18 562286128417 9935067008540 :=
  .step 980598 row34_1428 row34_1471 (by decide +kernel)

private theorem row34_1473 : Good 34 4 19 557627995767 10408811065896 :=
  .step 982251 row34_1421 row34_1472 (by decide +kernel)

private theorem row34_1474 : Good 34 4 20 553998862755 10893857253166 :=
  .step 983817 row34_1415 row34_1473 (by decide +kernel)

private theorem row34_1475 : Good 34 4 21 551462757343 11394609456439 :=
  .step 985305 row34_1411 row34_1474 (by decide +kernel)

private theorem row34_1476 : Good 34 4 22 548916583652 11890113682309 :=
  .step 986723 row34_1412 row34_1475 (by decide +kernel)

private theorem row34_1477 : Good 34 4 23 547423259848 12404722636716 :=
  .step 988076 row34_1401 row34_1476 (by decide +kernel)

private theorem row34_1478 : Good 34 1 21 323420093922 6654215468231 :=
  .step 984899 (.zero _ _) row34_1405 (by decide +kernel)

private theorem row34_1479 : Good 34 2 21 422675443394 8709372914908 :=
  .step 985035 row34_1478 row34_1406 (by decide +kernel)

private theorem row34_1480 : Good 34 3 21 482941562094 9963056607665 :=
  .step 985170 row34_1479 row34_1415 (by decide +kernel)

private theorem row34_1481 : Good 34 4 21 550395602889 11372260412171 :=
  .step 985278 row34_1480 row34_1474 (by decide +kernel)

private theorem row34_1482 : Good 34 1 20 339984315704 6656598119150 :=
  .step 983304 (.zero _ _) row34_1385 (by decide +kernel)

private theorem row34_1483 : Good 34 2 20 392960503646 7700165188534 :=
  .step 983476 row34_1482 row34_1386 (by decide +kernel)

private theorem row34_1484 : Good 34 3 20 466746316261 9159088300389 :=
  .step 983647 row34_1483 row34_1421 (by decide +kernel)

private theorem row34_1485 : Good 34 2 19 358938378556 6670794817604 :=
  .step 981831 (.zero _ _) row34_1422 (by decide +kernel)

private theorem row34_1486 : Good 34 2 17 398281349733 6610898352869 :=
  .step 978343 (.zero _ _) row34_1288 (by decide +kernel)

private theorem row34_1487 : Good 34 2 18 377983984776 6649181113986 :=
  .step 980122 (.zero _ _) row34_1486 (by decide +kernel)

private theorem row34_1488 : Good 34 3 18 456162561715 8037606631576 :=
  .step 980345 row34_1487 row34_1427 (by decide +kernel)

private theorem row34_1489 : Good 34 3 19 451216837046 8400456724396 :=
  .step 982012 row34_1485 row34_1488 (by decide +kernel)

private theorem row34_1490 : Good 34 2 18 377736622277 6644814459061 :=
  .step 980090 (.zero _ _) row34_1424 (by decide +kernel)

private theorem row34_1491 : Good 34 2 17 397651486467 6600412008330 :=
  .step 978275 (.zero _ _) row34_1425 (by decide +kernel)

private theorem row34_1492 : Good 34 3 17 439770496700 7306480057252 :=
  .step 978546 row34_1491 row34_1431 (by decide +kernel)

private theorem row34_1493 : Good 34 3 18 436609687470 7689703278479 :=
  .step 980313 row34_1490 row34_1492 (by decide +kernel)

private theorem row34_1494 : Good 34 3 17 439770569195 7306481274228 :=
  .step 978579 row34_1491 row34_1431 (by decide +kernel)

private theorem row34_1495 : Good 34 3 16 420528919676 6563294605673 :=
  .step 976666 (.zero _ _) row34_1433 (by decide +kernel)

private theorem row34_1496 : Good 34 3 13 492256716358 6222049199708 :=
  .step 970229 (.zero _ _) row34_1319 (by decide +kernel)

private theorem row34_1497 : Good 34 3 14 466983793495 6363886680447 :=
  .step 972507 (.zero _ _) row34_1496 (by decide +kernel)

private theorem row34_1498 : Good 34 3 15 443057745609 6476081620366 :=
  .step 974621 (.zero _ _) row34_1497 (by decide +kernel)

private theorem row34_1499 : Good 34 3 14 466656420951 6359383369244 :=
  .step 972424 (.zero _ _) row34_1449 (by decide +kernel)

private theorem row34_1500 : Good 34 3 13 491705224682 6215013702528 :=
  .step 970050 (.zero _ _) row34_1450 (by decide +kernel)

private theorem row34_1501 : Good 34 3 11 546306790001 5828344528600 :=
  .step 964798 (.zero _ _) row34_1330 (by decide +kernel)

private theorem row34_1502 : Good 34 3 12 518121663122 6037854942892 :=
  .step 967516 (.zero _ _) row34_1501 (by decide +kernel)

private theorem row34_1503 : Good 34 3 11 544534583988 5809375448806 :=
  .step 964636 (.zero _ _) row34_1454 (by decide +kernel)

private theorem row34_1504 : Good 34 4 1 943135027356 896510057663 :=
  .step 872922 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1505 : Good 34 4 2 891510048923 1700524637802 :=
  .step 908893 (.zero _ _) row34_1504 (by decide +kernel)

private theorem row34_1506 : Good 34 4 3 843462796131 2419887481477 :=
  .step 923940 (.zero _ _) row34_1505 (by decide +kernel)

private theorem row34_1507 : Good 34 4 4 798453688728 3061570584648 :=
  .step 933675 (.zero _ _) row34_1506 (by decide +kernel)

private theorem row34_1508 : Good 34 4 5 756156467923 3631906027425 :=
  .step 940906 (.zero _ _) row34_1507 (by decide +kernel)

private theorem row34_1509 : Good 34 4 6 716334929037 4136719436856 :=
  .step 946770 (.zero _ _) row34_1508 (by decide +kernel)

private theorem row34_1510 : Good 34 4 7 678793377285 4581348311017 :=
  .step 951638 (.zero _ _) row34_1509 (by decide +kernel)

private theorem row34_1511 : Good 34 4 8 643363658450 4970695565485 :=
  .step 955730 (.zero _ _) row34_1510 (by decide +kernel)

private theorem row34_1512 : Good 34 4 9 609904279777 5309330689706 :=
  .step 959379 (.zero _ _) row34_1511 (by decide +kernel)

private theorem row34_1513 : Good 34 4 10 578286341247 5601461517829 :=
  .step 962622 (.zero _ _) row34_1512 (by decide +kernel)

private theorem row34_1514 : Good 34 4 11 576541638714 6160074865552 :=
  .step 965541 row34_1503 row34_1513 (by decide +kernel)

private theorem row34_1515 : Good 34 4 12 573529771602 6699772172738 :=
  .step 968242 row34_1502 row34_1514 (by decide +kernel)

private theorem row34_1516 : Good 34 4 13 569321293315 7217842689897 :=
  .step 970673 row34_1500 row34_1515 (by decide +kernel)

private theorem row34_1517 : Good 34 4 14 564052489432 7712737532056 :=
  .step 972917 row34_1499 row34_1516 (by decide +kernel)

private theorem row34_1518 : Good 34 4 15 557855828797 8183360498500 :=
  .step 975042 row34_1498 row34_1517 (by decide +kernel)

private theorem row34_1519 : Good 34 4 16 550836020503 8628673341223 :=
  .step 976988 row34_1495 row34_1518 (by decide +kernel)

private theorem row34_1520 : Good 34 4 17 545168869947 9083076762499 :=
  .step 978848 row34_1494 row34_1519 (by decide +kernel)

private theorem row34_1521 : Good 34 4 18 539638813257 9528760622827 :=
  .step 980566 row34_1493 row34_1520 (by decide +kernel)

private theorem row34_1522 : Good 34 4 19 535141758974 9983051579488 :=
  .step 982221 row34_1489 row34_1521 (by decide +kernel)

private theorem row34_1523 : Good 34 4 20 531668497041 10448831388544 :=
  .step 983789 row34_1484 row34_1522 (by decide +kernel)

private theorem row34_1524 : Good 34 2 17 396973165510 6589138076548 :=
  .step 978241 (.zero _ _) row34_1429 (by decide +kernel)

private theorem row34_1525 : Good 34 3 17 419326588050 6963492792183 :=
  .step 978512 row34_1524 row34_1495 (by decide +kernel)

private theorem row34_1526 : Good 34 3 16 420401863767 6561291535444 :=
  .step 976630 (.zero _ _) row34_1498 (by decide +kernel)

private theorem row34_1527 : Good 34 3 15 442911001243 6473916341226 :=
  .step 974583 (.zero _ _) row34_1436 (by decide +kernel)

private theorem row34_1528 : Good 34 3 14 466457537350 6356653184161 :=
  .step 972382 (.zero _ _) row34_1500 (by decide +kernel)

private theorem row34_1529 : Good 34 3 13 491455727462 6211840019668 :=
  .step 970005 (.zero _ _) row34_1502 (by decide +kernel)

private theorem row34_1530 : Good 34 3 10 575741920297 5576403981405 :=
  .step 961740 (.zero _ _) row34_1201 (by decide +kernel)

private theorem row34_1531 : Good 34 3 11 545957240028 5824593948786 :=
  .step 964744 (.zero _ _) row34_1530 (by decide +kernel)

private theorem row34_1532 : Good 34 3 12 517788794180 6033955530240 :=
  .step 967467 (.zero _ _) row34_1531 (by decide +kernel)

private theorem row34_1533 : Good 34 4 1 943043089269 896393440952 :=
  .step 871428 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1534 : Good 34 4 2 891402358648 1700284725811 :=
  .step 908506 (.zero _ _) row34_1533 (by decide +kernel)

private theorem row34_1535 : Good 34 4 3 843349887760 2419527189526 :=
  .step 923716 (.zero _ _) row34_1534 (by decide +kernel)

private theorem row34_1536 : Good 34 4 4 798339549403 3061096046846 :=
  .step 933516 (.zero _ _) row34_1535 (by decide +kernel)

private theorem row34_1537 : Good 34 4 5 756043138708 3631324992048 :=
  .step 940783 (.zero _ _) row34_1536 (by decide +kernel)

private theorem row34_1538 : Good 34 4 6 716223583749 4136040265818 :=
  .step 946670 (.zero _ _) row34_1537 (by decide +kernel)

private theorem row34_1539 : Good 34 4 7 678684727503 4580579595889 :=
  .step 951554 (.zero _ _) row34_1538 (by decide +kernel)

private theorem row34_1540 : Good 34 4 8 643258079826 4969845381706 :=
  .step 955656 (.zero _ _) row34_1539 (by decide +kernel)

private theorem row34_1541 : Good 34 4 9 609802076202 5308407557402 :=
  .step 959315 (.zero _ _) row34_1540 (by decide +kernel)

private theorem row34_1542 : Good 34 4 10 578187629900 5600473026272 :=
  .step 962564 (.zero _ _) row34_1541 (by decide +kernel)

private theorem row34_1543 : Good 34 4 11 576447939416 6159044403602 :=
  .step 965488 row34_1503 row34_1542 (by decide +kernel)

private theorem row34_1544 : Good 34 4 12 573423602572 6698499775212 :=
  .step 968195 row34_1532 row34_1543 (by decide +kernel)

private theorem row34_1545 : Good 34 4 13 569207567092 7216367504786 :=
  .step 970628 row34_1529 row34_1544 (by decide +kernel)

private theorem row34_1546 : Good 34 4 14 563934187216 7711086167586 :=
  .step 972877 row34_1528 row34_1545 (by decide +kernel)

private theorem row34_1547 : Good 34 4 15 557735840742 8181566825993 :=
  .step 975004 row34_1527 row34_1546 (by decide +kernel)

private theorem row34_1548 : Good 34 4 16 550715425693 8626751110983 :=
  .step 976952 row34_1526 row34_1547 (by decide +kernel)

private theorem row34_1549 : Good 34 4 17 544011046787 9063473993253 :=
  .step 978814 row34_1525 row34_1548 (by decide +kernel)

private theorem row34_1550 : Good 34 4 18 538539806004 9509062399732 :=
  .step 980535 row34_1493 row34_1549 (by decide +kernel)

private theorem row34_1551 : Good 34 4 19 534098517392 9963316020874 :=
  .step 982191 row34_1489 row34_1550 (by decide +kernel)

private theorem row34_1552 : Good 34 2 18 377384964919 6638613638349 :=
  .step 980058 (.zero _ _) row34_1491 (by decide +kernel)

private theorem row34_1553 : Good 34 3 18 417189474264 7344610375365 :=
  .step 980282 row34_1552 row34_1525 (by decide +kernel)

private theorem row34_1554 : Good 34 3 17 398943025313 6621951784292 :=
  .step 978478 (.zero _ _) row34_1526 (by decide +kernel)

private theorem row34_1555 : Good 34 3 16 420261831026 6559086574634 :=
  .step 976594 (.zero _ _) row34_1527 (by decide +kernel)

private theorem row34_1556 : Good 34 3 15 442745353783 6471475336389 :=
  .step 974544 (.zero _ _) row34_1499 (by decide +kernel)

private theorem row34_1557 : Good 34 3 14 466219841692 6353394795050 :=
  .step 972341 (.zero _ _) row34_1529 (by decide +kernel)

private theorem row34_1558 : Good 34 3 12 517313927351 6028401965868 :=
  .step 967418 (.zero _ _) row34_1452 (by decide +kernel)

private theorem row34_1559 : Good 34 3 13 490687219709 6202088086452 :=
  .step 969915 (.zero _ _) row34_1558 (by decide +kernel)

private theorem row34_1560 : Good 34 3 12 516436840184 6018161972076 :=
  .step 967369 (.zero _ _) row34_1503 (by decide +kernel)

private theorem row34_1561 : Good 34 4 1 942945287497 896271198110 :=
  .step 869844 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1562 : Good 34 4 2 891288844387 1700033953968 :=
  .step 908114 (.zero _ _) row34_1561 (by decide +kernel)

private theorem row34_1563 : Good 34 4 3 843231319333 2419151053812 :=
  .step 923489 (.zero _ _) row34_1562 (by decide +kernel)

private theorem row34_1564 : Good 34 4 4 798220006105 3060601283946 :=
  .step 933356 (.zero _ _) row34_1563 (by decide +kernel)

private theorem row34_1565 : Good 34 4 5 755924649480 3630719727979 :=
  .step 940659 (.zero _ _) row34_1564 (by decide +kernel)

private theorem row34_1566 : Good 34 4 6 716107310793 4135333227654 :=
  .step 946569 (.zero _ _) row34_1565 (by decide +kernel)

private theorem row34_1567 : Good 34 4 7 678571371413 4579779722928 :=
  .step 951469 (.zero _ _) row34_1566 (by decide +kernel)

private theorem row34_1568 : Good 34 4 8 643148076162 4968961644380 :=
  .step 955583 (.zero _ _) row34_1567 (by decide +kernel)

private theorem row34_1569 : Good 34 4 9 609695645117 5307448255922 :=
  .step 959250 (.zero _ _) row34_1568 (by decide +kernel)

private theorem row34_1570 : Good 34 4 10 578084910626 5599446346726 :=
  .step 962506 (.zero _ _) row34_1569 (by decide +kernel)

private theorem row34_1571 : Good 34 4 11 548199348762 5848849267910 :=
  .step 965436 (.zero _ _) row34_1570 (by decide +kernel)

private theorem row34_1572 : Good 34 4 12 546561589482 6377065121984 :=
  .step 968099 row34_1560 row34_1571 (by decide +kernel)

private theorem row34_1573 : Good 34 4 13 543687431946 6885807180788 :=
  .step 970540 row34_1559 row34_1572 (by decide +kernel)

private theorem row34_1574 : Good 34 4 14 539711449012 7373393303688 :=
  .step 972836 row34_1557 row34_1573 (by decide +kernel)

private theorem row34_1575 : Good 34 4 15 534745031417 7838297733419 :=
  .step 974966 row34_1556 row34_1574 (by decide +kernel)

private theorem row34_1576 : Good 34 4 16 528892532833 8279298273302 :=
  .step 976917 row34_1555 row34_1575 (by decide +kernel)

private theorem row34_1577 : Good 34 4 17 522261386477 8695617493210 :=
  .step 978781 row34_1554 row34_1576 (by decide +kernel)

private theorem row34_1578 : Good 34 4 18 516908646615 9121733885605 :=
  .step 980503 row34_1553 row34_1577 (by decide +kernel)

private theorem row34_1579 : Good 34 3 17 398809432976 6619715754862 :=
  .step 978444 (.zero _ _) row34_1555 (by decide +kernel)

private theorem row34_1580 : Good 34 4 17 522254350617 8695498641248 :=
  .step 978747 row34_1579 row34_1576 (by decide +kernel)

private theorem row34_1581 : Good 34 3 15 442555753297 6468685021410 :=
  .step 974505 (.zero _ _) row34_1528 (by decide +kernel)

private theorem row34_1582 : Good 34 3 16 419923166145 6553763987152 :=
  .step 976522 (.zero _ _) row34_1581 (by decide +kernel)

private theorem row34_1583 : Good 34 3 13 491138817434 6207814961511 :=
  .step 969960 (.zero _ _) row34_1532 (by decide +kernel)

private theorem row34_1584 : Good 34 3 14 465918171299 6349265275102 :=
  .step 972299 (.zero _ _) row34_1583 (by decide +kernel)

private theorem row34_1585 : Good 34 3 15 442042235064 6461143169886 :=
  .step 974428 (.zero _ _) row34_1584 (by decide +kernel)

private theorem row34_1586 : Good 34 3 14 465488755725 6343395494526 :=
  .step 972258 (.zero _ _) row34_1559 (by decide +kernel)

private theorem row34_1587 : Good 34 3 13 489854081322 6191539430589 :=
  .step 969869 (.zero _ _) row34_1560 (by decide +kernel)

private theorem row34_1588 : Good 34 4 1 942728924373 896006847148 :=
  .step 866359 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1589 : Good 34 4 2 891041186783 1699493829750 :=
  .step 907312 (.zero _ _) row34_1588 (by decide +kernel)

private theorem row34_1590 : Good 34 4 3 842974462098 2418343500444 :=
  .step 923031 (.zero _ _) row34_1589 (by decide +kernel)

private theorem row34_1591 : Good 34 4 4 797962159852 3059541438500 :=
  .step 933034 (.zero _ _) row34_1590 (by decide +kernel)

private theorem row34_1592 : Good 34 4 5 755669863835 3629425484022 :=
  .step 940410 (.zero _ _) row34_1591 (by decide +kernel)

private theorem row34_1593 : Good 34 4 6 715857897196 4133823690928 :=
  .step 946367 (.zero _ _) row34_1592 (by decide +kernel)

private theorem row34_1594 : Good 34 4 7 678325462174 4578051602179 :=
  .step 951213 (.zero _ _) row34_1593 (by decide +kernel)

private theorem row34_1595 : Good 34 4 8 642909805252 4967054318259 :=
  .step 955435 (.zero _ _) row34_1594 (by decide +kernel)

private theorem row34_1596 : Good 34 4 9 609465437761 5305379963269 :=
  .step 959119 (.zero _ _) row34_1595 (by decide +kernel)

private theorem row34_1597 : Good 34 4 10 577863027557 5597235039584 :=
  .step 962390 (.zero _ _) row34_1596 (by decide +kernel)

private theorem row34_1598 : Good 34 4 11 547985825720 5846511293171 :=
  .step 965330 (.zero _ _) row34_1597 (by decide +kernel)

private theorem row34_1599 : Good 34 4 12 519727536120 6056811984013 :=
  .step 968002 (.zero _ _) row34_1598 (by decide +kernel)

private theorem row34_1600 : Good 34 4 13 518190790237 6556356974316 :=
  .step 970496 row34_1587 row34_1599 (by decide +kernel)

private theorem row34_1601 : Good 34 4 14 515485669990 7036424932775 :=
  .step 972754 row34_1586 row34_1600 (by decide +kernel)

private theorem row34_1602 : Good 34 4 15 511723616965 7495301591382 :=
  .step 974851 row34_1585 row34_1601 (by decide +kernel)

private theorem row34_1603 : Good 34 4 16 507030355579 7931913894537 :=
  .step 976845 row34_1582 row34_1602 (by decide +kernel)

private theorem row34_1604 : Good 34 3 15 441633919027 6455157897091 :=
  .step 974389 (.zero _ _) row34_1586 (by decide +kernel)

private theorem row34_1605 : Good 34 3 14 464697370916 6332593738950 :=
  .step 972216 (.zero _ _) row34_1587 (by decide +kernel)

private theorem row34_1606 : Good 34 4 1 942608206773 895862671091 :=
  .step 864426 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1607 : Good 34 4 2 890905004988 1699200596962 :=
  .step 906902 (.zero _ _) row34_1606 (by decide +kernel)

private theorem row34_1608 : Good 34 4 3 842834195935 2417906409554 :=
  .step 922799 (.zero _ _) row34_1607 (by decide +kernel)

private theorem row34_1609 : Good 34 4 4 797821985456 3058969181935 :=
  .step 932872 (.zero _ _) row34_1608 (by decide +kernel)

private theorem row34_1610 : Good 34 4 5 755531795420 3628727995524 :=
  .step 940285 (.zero _ _) row34_1609 (by decide +kernel)

private theorem row34_1611 : Good 34 4 6 715723078114 4133011501536 :=
  .step 946266 (.zero _ _) row34_1610 (by decide +kernel)

private theorem row34_1612 : Good 34 4 7 678194496560 4577134957167 :=
  .step 951127 (.zero _ _) row34_1611 (by decide +kernel)

private theorem row34_1613 : Good 34 4 8 642783042800 4966043201734 :=
  .step 955360 (.zero _ _) row34_1612 (by decide +kernel)

private theorem row34_1614 : Good 34 4 9 609343121180 5304284491694 :=
  .step 959054 (.zero _ _) row34_1613 (by decide +kernel)

private theorem row34_1615 : Good 34 4 10 577745216731 5596064281748 :=
  .step 962331 (.zero _ _) row34_1614 (by decide +kernel)

private theorem row34_1616 : Good 34 4 11 547872550742 5845274217424 :=
  .step 965277 (.zero _ _) row34_1615 (by decide +kernel)

private theorem row34_1617 : Good 34 4 12 519618773692 6055517053730 :=
  .step 967954 (.zero _ _) row34_1616 (by decide +kernel)

private theorem row34_1618 : Good 34 4 13 492887471310 6230143587394 :=
  .step 970452 (.zero _ _) row34_1617 (by decide +kernel)

private theorem row34_1619 : Good 34 4 14 491440455814 6702671160866 :=
  .step 972713 row34_1605 row34_1618 (by decide +kernel)

private theorem row34_1620 : Good 34 4 15 488889080560 7155758299518 :=
  .step 974813 row34_1604 row34_1619 (by decide +kernel)

private theorem row34_1621 : Good 34 4 1 942334485701 895543478440 :=
  .step 860073 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1622 : Good 34 4 2 890601063015 1698554749262 :=
  .step 906063 (.zero _ _) row34_1621 (by decide +kernel)

private theorem row34_1623 : Good 34 4 3 842523488217 2416947034314 :=
  .step 922329 (.zero _ _) row34_1622 (by decide +kernel)

private theorem row34_1624 : Good 34 4 4 797512890682 3057716127920 :=
  .step 932544 (.zero _ _) row34_1623 (by decide +kernel)

private theorem row34_1625 : Good 34 4 5 755228353127 3627203743234 :=
  .step 940033 (.zero _ _) row34_1624 (by decide +kernel)

private theorem row34_1626 : Good 34 4 6 715427455905 4131239048746 :=
  .step 946061 (.zero _ _) row34_1625 (by decide +kernel)

private theorem row34_1627 : Good 34 4 7 677907908577 4575137304967 :=
  .step 950954 (.zero _ _) row34_1626 (by decide +kernel)

private theorem row34_1628 : Good 34 4 8 642506185773 4963842807315 :=
  .step 955211 (.zero _ _) row34_1627 (by decide +kernel)

private theorem row34_1629 : Good 34 4 9 609076338541 5301902845336 :=
  .step 958923 (.zero _ _) row34_1628 (by decide +kernel)

private theorem row34_1630 : Good 34 4 10 577488627009 5593521779003 :=
  .step 962214 (.zero _ _) row34_1629 (by decide +kernel)

private theorem row34_1631 : Good 34 4 11 547626118412 5842590031994 :=
  .step 965171 (.zero _ _) row34_1630 (by decide +kernel)

private theorem row34_1632 : Good 34 4 12 519382365488 6052709186513 :=
  .step 967857 (.zero _ _) row34_1631 (by decide +kernel)

private theorem row34_1633 : Good 34 4 13 492660900354 6227228994241 :=
  .step 970363 (.zero _ _) row34_1632 (by decide +kernel)

private theorem row34_1634 : Good 34 4 14 467370285438 6369221620369 :=
  .step 972631 (.zero _ _) row34_1633 (by decide +kernel)

private theorem row34_1635 : Good 34 4 1 942177179530 895364348668 :=
  .step 857590 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1636 : Good 34 4 2 890429236479 1698194382378 :=
  .step 905634 (.zero _ _) row34_1635 (by decide +kernel)

private theorem row34_1637 : Good 34 4 3 842349200508 2416413727423 :=
  .step 922091 (.zero _ _) row34_1636 (by decide +kernel)

private theorem row34_1638 : Good 34 4 4 797340375836 3057021573159 :=
  .step 932379 (.zero _ _) row34_1637 (by decide +kernel)

private theorem row34_1639 : Good 34 4 5 755059575764 3626360658466 :=
  .step 939906 (.zero _ _) row34_1638 (by decide +kernel)

private theorem row34_1640 : Good 34 4 6 715263468825 4130260435025 :=
  .step 945958 (.zero _ _) row34_1639 (by decide +kernel)

private theorem row34_1641 : Good 34 4 7 677749306868 4574036231815 :=
  .step 950868 (.zero _ _) row34_1640 (by decide +kernel)

private theorem row34_1642 : Good 34 4 8 642353267642 4962631753053 :=
  .step 955137 (.zero _ _) row34_1641 (by decide +kernel)

private theorem row34_1643 : Good 34 4 9 608929196009 5300593409212 :=
  .step 958857 (.zero _ _) row34_1642 (by decide +kernel)

private theorem row34_1644 : Good 34 4 10 577347279458 5592125182271 :=
  .step 962155 (.zero _ _) row34_1643 (by decide +kernel)

private theorem row34_1645 : Good 34 4 11 547490525353 5841116962413 :=
  .step 965118 (.zero _ _) row34_1644 (by decide +kernel)

private theorem row34_1646 : Good 34 4 12 519252437410 6051169683486 :=
  .step 967809 (.zero _ _) row34_1645 (by decide +kernel)

private theorem row34_1647 : Good 34 4 13 492536481691 6225632009264 :=
  .step 970318 (.zero _ _) row34_1646 (by decide +kernel)

private theorem row34_1648 : Good 34 4 1 942002272930 895168418935 :=
  .step 854845 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1649 : Good 34 4 2 890240439380 1697801948644 :=
  .step 905199 (.zero _ _) row34_1648 (by decide +kernel)

private theorem row34_1650 : Good 34 4 3 842158758927 2415834564178 :=
  .step 921851 (.zero _ _) row34_1649 (by decide +kernel)

private theorem row34_1651 : Good 34 4 4 797152479600 3056268629165 :=
  .step 932212 (.zero _ _) row34_1650 (by decide +kernel)

private theorem row34_1652 : Good 34 4 5 754876191106 3625448066152 :=
  .step 939778 (.zero _ _) row34_1651 (by decide +kernel)

private theorem row34_1653 : Good 34 4 6 715085645408 4129202615411 :=
  .step 945855 (.zero _ _) row34_1652 (by decide +kernel)

private theorem row34_1654 : Good 34 4 7 677577558116 4572847141224 :=
  .step 950781 (.zero _ _) row34_1653 (by decide +kernel)

private theorem row34_1655 : Good 34 4 8 642187854849 4961324885332 :=
  .step 955062 (.zero _ _) row34_1654 (by decide +kernel)

private theorem row34_1656 : Good 34 4 9 608770209756 5299181597510 :=
  .step 958791 (.zero _ _) row34_1655 (by decide +kernel)

private theorem row34_1657 : Good 34 4 10 577194703166 5590620544675 :=
  .step 962096 (.zero _ _) row34_1656 (by decide +kernel)

private theorem row34_1658 : Good 34 4 11 547344284862 5839531008920 :=
  .step 965065 (.zero _ _) row34_1657 (by decide +kernel)

private theorem row34_1659 : Good 34 4 12 519112383958 6049512879948 :=
  .step 967760 (.zero _ _) row34_1658 (by decide +kernel)

private theorem row34_1660 : Good 34 4 1 941580353098 894707782051 :=
  .step 848291 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1661 : Good 34 4 2 889793367649 1696885447492 :=
  .step 904305 (.zero _ _) row34_1660 (by decide +kernel)

private theorem row34_1662 : Good 34 4 3 841711853926 2414488285736 :=
  .step 921365 (.zero _ _) row34_1661 (by decide +kernel)

private theorem row34_1663 : Good 34 4 4 796714151683 3054524767600 :=
  .step 931877 (.zero _ _) row34_1662 (by decide +kernel)

private theorem row34_1664 : Good 34 4 5 754450207206 3623340491936 :=
  .step 939522 (.zero _ _) row34_1663 (by decide +kernel)

private theorem row34_1665 : Good 34 4 6 714673869514 4126764986604 :=
  .step 945648 (.zero _ _) row34_1664 (by decide +kernel)

private theorem row34_1666 : Good 34 4 7 677180841965 4570111990345 :=
  .step 950606 (.zero _ _) row34_1665 (by decide +kernel)

private theorem row34_1667 : Good 34 4 8 641806558346 4958323454434 :=
  .step 954911 (.zero _ _) row34_1666 (by decide +kernel)

private theorem row34_1668 : Good 34 4 9 608404395557 5295943760807 :=
  .step 958659 (.zero _ _) row34_1667 (by decide +kernel)

private theorem row34_1669 : Good 34 4 10 576844192853 5587174167802 :=
  .step 961978 (.zero _ _) row34_1668 (by decide +kernel)

private theorem row34_1670 : Good 34 4 11 547008764793 5835902122193 :=
  .step 964958 (.zero _ _) row34_1669 (by decide +kernel)

private theorem row34_1671 : Good 34 4 1 941003103000 894099109841 :=
  .step 839476 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1672 : Good 34 4 2 889197898350 1695687141045 :=
  .step 903382 (.zero _ _) row34_1671 (by decide +kernel)

private theorem row34_1673 : Good 34 4 3 841124130008 2412740038168 :=
  .step 920870 (.zero _ _) row34_1672 (by decide +kernel)

private theorem row34_1674 : Good 34 4 4 796142358573 3052271638012 :=
  .step 931538 (.zero _ _) row34_1673 (by decide +kernel)

private theorem row34_1675 : Good 34 4 5 753897718580 3620628057432 :=
  .step 939263 (.zero _ _) row34_1674 (by decide +kernel)

private theorem row34_1676 : Good 34 4 6 714142186125 4123637828680 :=
  .step 945439 (.zero _ _) row34_1675 (by decide +kernel)

private theorem row34_1677 : Good 34 4 7 676670477869 4566612813372 :=
  .step 950430 (.zero _ _) row34_1676 (by decide +kernel)

private theorem row34_1678 : Good 34 4 8 641317556103 4954492937821 :=
  .step 954760 (.zero _ _) row34_1677 (by decide +kernel)

private theorem row34_1679 : Good 34 4 9 607936452813 5291819942398 :=
  .step 958526 (.zero _ _) row34_1678 (by decide +kernel)

private theorem row34_1680 : Good 34 4 10 576396824870 5582792644372 :=
  .step 961859 (.zero _ _) row34_1679 (by decide +kernel)

private theorem row34_1681 : Good 34 4 1 940089852041 893170541203 :=
  .step 825877 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1682 : Good 34 4 2 888283172999 1693881128110 :=
  .step 902427 (.zero _ _) row34_1681 (by decide +kernel)

private theorem row34_1683 : Good 34 4 3 840234031963 2410126370197 :=
  .step 920367 (.zero _ _) row34_1682 (by decide +kernel)

private theorem row34_1684 : Good 34 4 4 795284149856 3048922833493 :=
  .step 931194 (.zero _ _) row34_1683 (by decide +kernel)

private theorem row34_1685 : Good 34 4 5 753073898390 3616615215456 :=
  .step 939001 (.zero _ _) row34_1684 (by decide +kernel)

private theorem row34_1686 : Good 34 4 6 713353451292 4119029237690 :=
  .step 945229 (.zero _ _) row34_1685 (by decide +kernel)

private theorem row34_1687 : Good 34 4 7 675916522579 4561472671358 :=
  .step 950253 (.zero _ _) row34_1686 (by decide +kernel)

private theorem row34_1688 : Good 34 4 8 640597662435 4948881665310 :=
  .step 954608 (.zero _ _) row34_1687 (by decide +kernel)

private theorem row34_1689 : Good 34 4 9 607249610870 5285793707654 :=
  .step 958392 (.zero _ _) row34_1688 (by decide +kernel)

private theorem row34_1690 : Good 34 4 1 937809901036 890942272693 :=
  .step 793670 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1691 : Good 34 4 2 886075238630 1689609774692 :=
  .step 901437 (.zero _ _) row34_1690 (by decide +kernel)

private theorem row34_1692 : Good 34 4 3 838120245892 2404004245085 :=
  .step 919854 (.zero _ _) row34_1691 (by decide +kernel)

private theorem row34_1693 : Good 34 4 4 793267579361 3041135224067 :=
  .step 930846 (.zero _ _) row34_1692 (by decide +kernel)

private theorem row34_1694 : Good 34 4 5 751153189212 3607336973846 :=
  .step 938738 (.zero _ _) row34_1693 (by decide +kernel)

private theorem row34_1695 : Good 34 4 6 711521379156 4108398743446 :=
  .step 944910 (.zero _ _) row34_1694 (by decide +kernel)

private theorem row34_1696 : Good 34 4 7 674174006476 4549663784310 :=
  .step 950076 (.zero _ _) row34_1695 (by decide +kernel)

private theorem row34_1697 : Good 34 4 8 638940846598 4936034978070 :=
  .step 954455 (.zero _ _) row34_1696 (by decide +kernel)

private theorem row34_1698 : Good 34 5 1 943526869012 897028112194 :=
  .step 879344 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1699 : Good 34 5 2 891979994979 1701597081345 :=
  .step 910750 (.zero _ _) row34_1698 (by decide +kernel)

private theorem row34_1700 : Good 34 5 3 843961354985 2421505613158 :=
  .step 925037 (.zero _ _) row34_1699 (by decide +kernel)

private theorem row34_1701 : Good 34 5 4 798961276338 3063708731395 :=
  .step 934456 (.zero _ _) row34_1700 (by decide +kernel)

private theorem row34_1702 : Good 34 5 5 756663008679 3634530903322 :=
  .step 941513 (.zero _ _) row34_1701 (by decide +kernel)

private theorem row34_1703 : Good 34 5 6 716834560529 4139794594249 :=
  .step 947266 (.zero _ _) row34_1702 (by decide +kernel)

private theorem row34_1704 : Good 34 5 7 679282528980 4584836208685 :=
  .step 952058 (.zero _ _) row34_1703 (by decide +kernel)

private theorem row34_1705 : Good 34 5 8 677177648836 5246149394891 :=
  .step 956094 row34_1697 row34_1704 (by decide +kernel)

private theorem row34_1706 : Good 34 5 9 673542061947 5888849513035 :=
  .step 959701 row34_1689 row34_1705 (by decide +kernel)

private theorem row34_1707 : Good 34 5 10 668507401308 6509951846040 :=
  .step 962910 row34_1680 row34_1706 (by decide +kernel)

private theorem row34_1708 : Good 34 5 11 662228793647 7107197181540 :=
  .step 965853 row34_1670 row34_1707 (by decide +kernel)

private theorem row34_1709 : Good 34 5 12 654852084998 7678781124683 :=
  .step 968480 row34_1659 row34_1708 (by decide +kernel)

private theorem row34_1710 : Good 34 5 13 646505500057 8223208209453 :=
  .step 970892 row34_1647 row34_1709 (by decide +kernel)

private theorem row34_1711 : Good 34 5 14 637314034801 8739414863435 :=
  .step 973121 row34_1634 row34_1710 (by decide +kernel)

private theorem row34_1712 : Good 34 5 15 629713952983 9261537781644 :=
  .step 975231 row34_1620 row34_1711 (by decide +kernel)

private theorem row34_1713 : Good 34 5 16 623443752076 9790044051704 :=
  .step 977165 row34_1603 row34_1712 (by decide +kernel)

private theorem row34_1714 : Good 34 5 17 618281360960 10325068573333 :=
  .step 979014 row34_1580 row34_1713 (by decide +kernel)

private theorem row34_1715 : Good 34 5 18 613118330854 10849897551449 :=
  .step 980755 row34_1578 row34_1714 (by decide +kernel)

private theorem row34_1716 : Good 34 5 19 609100039833 11386298570559 :=
  .step 982370 row34_1551 row34_1715 (by decide +kernel)

private theorem row34_1717 : Good 34 5 20 605168440938 11916488387316 :=
  .step 983930 row34_1523 row34_1716 (by decide +kernel)

private theorem row34_1718 : Good 34 5 21 602391311915 12463149495709 :=
  .step 985412 row34_1481 row34_1717 (by decide +kernel)

private theorem row34_1719 : Good 34 5 22 599683686181 13005835822604 :=
  .step 986825 row34_1476 row34_1718 (by decide +kernel)

private theorem row34_1720 : Good 34 5 23 597040911315 13544642994853 :=
  .step 988149 row34_1477 row34_1719 (by decide +kernel)

private theorem row34_1721 : Good 34 5 24 595612904086 14107357270165 :=
  .step 989441 row34_1399 row34_1720 (by decide +kernel)

private theorem row34_1722 : Good 34 5 25 594169687458 14666853895906 :=
  .step 990680 row34_1400 row34_1721 (by decide +kernel)

private theorem row34_1723 : Good 34 5 26 592981198408 15230104849965 :=
  .step 991869 row34_1365 row34_1722 (by decide +kernel)

private theorem row34_1724 : Good 34 5 27 591796558157 15791097702624 :=
  .step 993014 row34_1366 row34_1723 (by decide +kernel)

private theorem row34_1725 : Good 34 5 28 590605259309 16349549763003 :=
  .step 994116 row34_1367 row34_1724 (by decide +kernel)

private theorem row34_1726 : Good 34 5 29 590366460709 16933256008915 :=
  .step 995180 row34_1238 row34_1725 (by decide +kernel)

private theorem row34_1727 : Good 34 5 30 590058030405 17514407376425 :=
  .step 996207 row34_1239 row34_1726 (by decide +kernel)

private theorem row34_1728 : Good 34 5 31 589672240204 18092557877120 :=
  .step 997201 row34_1240 row34_1727 (by decide +kernel)

private theorem row34_1729 : Good 34 5 32 589201591046 18667237835441 :=
  .step 998163 row34_1241 row34_1728 (by decide +kernel)

private theorem row34_1730 : Good 34 5 33 588638868193 19237956767020 :=
  .step 999095 row34_1242 row34_1729 (by decide +kernel)

private theorem row34_1731 : Good 34 1 26 250470237883 6402326190246 :=
  .step 991761 (.zero _ _) row34_789 (by decide +kernel)

private theorem row34_1732 : Good 34 1 27 237861801868 6317582771857 :=
  .step 992910 (.zero _ _) row34_1731 (by decide +kernel)

private theorem row34_1733 : Good 34 2 26 467276030570 11978554312494 :=
  .step 991783 row34_1731 row34_893 (by decide +kernel)

private theorem row34_1734 : Good 34 2 27 455727755142 12137066447437 :=
  .step 992930 row34_1732 row34_1733 (by decide +kernel)

private theorem row34_1735 : Good 34 3 26 533098391948 13676464539048 :=
  .step 991805 row34_1733 row34_1255 (by decide +kernel)

private theorem row34_1736 : Good 34 3 27 529203779641 14105147157554 :=
  .step 992951 row34_1734 row34_1735 (by decide +kernel)

private theorem row34_1737 : Good 34 4 26 565295581682 14510797193286 :=
  .step 991826 row34_1735 row34_1400 (by decide +kernel)

private theorem row34_1738 : Good 34 4 27 563478862069 15027177516099 :=
  .step 992972 row34_1736 row34_1737 (by decide +kernel)

private theorem row34_1739 : Good 34 4 28 562436991798 15561632872636 :=
  .step 994076 row34_1251 row34_1738 (by decide +kernel)

private theorem row34_1740 : Good 34 1 25 263540746517 6473275929050 :=
  .step 990477 (.zero _ _) row34_1371 (by decide +kernel)

private theorem row34_1741 : Good 34 2 25 451290634001 11111657233564 :=
  .step 990522 row34_1740 row34_1372 (by decide +kernel)

private theorem row34_1742 : Good 34 1 24 277481072004 6538804107946 :=
  .step 989206 (.zero _ _) row34_1256 (by decide +kernel)

private theorem row34_1743 : Good 34 1 23 292173156579 6593631197086 :=
  .step 987879 (.zero _ _) row34_922 (by decide +kernel)

private theorem row34_1744 : Good 34 2 23 471037307941 10658459090940 :=
  .step 987953 row34_1743 row34_923 (by decide +kernel)

private theorem row34_1745 : Good 34 2 24 461259669881 10897105951065 :=
  .step 989253 row34_1742 row34_1744 (by decide +kernel)

private theorem row34_1746 : Good 34 3 24 517178995669 12229046680863 :=
  .step 989324 row34_1745 row34_1377 (by decide +kernel)

private theorem row34_1747 : Good 34 3 25 513854788198 12663627293111 :=
  .step 990567 row34_1741 row34_1746 (by decide +kernel)

private theorem row34_1748 : Good 34 4 24 545895621231 12915548830268 :=
  .step 989371 row34_1746 row34_1477 (by decide +kernel)

private theorem row34_1749 : Good 34 4 25 544279163035 13421132278381 :=
  .step 990612 row34_1747 row34_1748 (by decide +kernel)

private theorem row34_1750 : Good 34 1 23 292020604961 6590156955399 :=
  .step 987830 (.zero _ _) row34_1262 (by decide +kernel)

private theorem row34_1751 : Good 34 2 23 440710700455 9965893394167 :=
  .step 987904 row34_1750 row34_1379 (by decide +kernel)

private theorem row34_1752 : Good 34 3 23 498123113990 11275777953302 :=
  .step 987978 row34_1751 row34_1412 (by decide +kernel)

private theorem row34_1753 : Good 34 1 22 307290148284 6628439790646 :=
  .step 986387 (.zero _ _) row34_1402 (by decide +kernel)

private theorem row34_1754 : Good 34 1 21 323562317070 6657155971024 :=
  .step 984926 (.zero _ _) row34_1381 (by decide +kernel)

private theorem row34_1755 : Good 34 2 21 439420941015 9057290255650 :=
  .step 985062 row34_1754 row34_1382 (by decide +kernel)

private theorem row34_1756 : Good 34 2 22 432728513778 9350943631744 :=
  .step 986491 row34_1753 row34_1755 (by decide +kernel)

private theorem row34_1757 : Good 34 3 22 480398522286 10390356364151 :=
  .step 986594 row34_1756 row34_1480 (by decide +kernel)

private theorem row34_1758 : Good 34 4 22 546850952093 11844809345132 :=
  .step 986697 row34_1757 row34_1481 (by decide +kernel)

private theorem row34_1759 : Good 34 4 23 544386585810 12335080736794 :=
  .step 988051 row34_1752 row34_1758 (by decide +kernel)

private theorem row34_1760 : Good 34 1 22 307171828840 6625873343074 :=
  .step 986361 (.zero _ _) row34_1754 (by decide +kernel)

private theorem row34_1761 : Good 34 2 22 416825036674 9004678650187 :=
  .step 986465 row34_1760 row34_1479 (by decide +kernel)

private theorem row34_1762 : Good 34 1 20 340526066848 6667232368149 :=
  .step 983362 (.zero _ _) row34_1275 (by decide +kernel)

private theorem row34_1763 : Good 34 1 21 323251500345 6650733029376 :=
  .step 984872 (.zero _ _) row34_1762 (by decide +kernel)

private theorem row34_1764 : Good 34 2 21 406027740182 8363874236519 :=
  .step 985008 row34_1763 row34_1414 (by decide +kernel)

private theorem row34_1765 : Good 34 3 21 482097176565 9945460007292 :=
  .step 985143 row34_1764 row34_1415 (by decide +kernel)

private theorem row34_1766 : Good 34 3 22 478791386365 10355255733743 :=
  .step 986568 row34_1761 row34_1765 (by decide +kernel)

private theorem row34_1767 : Good 34 1 21 323038503923 6646337569103 :=
  .step 984845 (.zero _ _) row34_1413 (by decide +kernel)

private theorem row34_1768 : Good 34 2 21 389413799102 8019431084396 :=
  .step 984981 row34_1767 row34_1483 (by decide +kernel)

private theorem row34_1769 : Good 34 3 21 462824232929 9544026208463 :=
  .step 985116 row34_1768 row34_1484 (by decide +kernel)

private theorem row34_1770 : Good 34 1 20 339402198419 6645188007638 :=
  .step 983275 (.zero _ _) row34_1417 (by decide +kernel)

private theorem row34_1771 : Good 34 2 20 375491445800 7355725351133 :=
  .step 983447 row34_1770 row34_1418 (by decide +kernel)

private theorem row34_1772 : Good 34 2 19 359094625197 6673714352261 :=
  .step 981861 (.zero _ _) row34_1419 (by decide +kernel)

private theorem row34_1773 : Good 34 3 19 469761880541 8749322428575 :=
  .step 982042 row34_1772 row34_1420 (by decide +kernel)

private theorem row34_1774 : Good 34 3 20 464973847675 9123961883311 :=
  .step 983619 row34_1771 row34_1773 (by decide +kernel)

private theorem row34_1775 : Good 34 4 20 530588125581 10427318253112 :=
  .step 983760 row34_1774 row34_1551 (by decide +kernel)

private theorem row34_1776 : Good 34 4 21 527151782454 10885917608209 :=
  .step 985251 row34_1769 row34_1775 (by decide +kernel)

private theorem row34_1777 : Good 34 4 22 524702751674 11359326402605 :=
  .step 986671 row34_1766 row34_1776 (by decide +kernel)

private theorem row34_1778 : Good 34 2 19 358751730003 6667310837800 :=
  .step 981771 (.zero _ _) row34_1487 (by decide +kernel)

private theorem row34_1779 : Good 34 3 19 432648994010 8051627952383 :=
  .step 981982 row34_1778 row34_1493 (by decide +kernel)

private theorem row34_1780 : Good 34 4 19 512623035519 9557428211302 :=
  .step 982161 row34_1779 row34_1578 (by decide +kernel)

private theorem row34_1781 : Good 34 2 18 376740588006 6627264236086 :=
  .step 980026 (.zero _ _) row34_1524 (by decide +kernel)

private theorem row34_1782 : Good 34 3 18 397811676515 7000683972320 :=
  .step 980250 row34_1781 row34_1554 (by decide +kernel)

private theorem row34_1783 : Good 34 3 16 420103862343 6556602246916 :=
  .step 976558 (.zero _ _) row34_1556 (by decide +kernel)

private theorem row34_1784 : Good 34 3 17 398658841498 6617198111089 :=
  .step 978411 (.zero _ _) row34_1783 (by decide +kernel)

private theorem row34_1785 : Good 34 3 15 442329353565 6465357515317 :=
  .step 974467 (.zero _ _) row34_1557 (by decide +kernel)

private theorem row34_1786 : Good 34 4 14 515507818557 7036732666165 :=
  .step 972795 row34_1584 row34_1600 (by decide +kernel)

private theorem row34_1787 : Good 34 4 15 511759476931 7495835229687 :=
  .step 974889 row34_1785 row34_1786 (by decide +kernel)

private theorem row34_1788 : Good 34 4 16 507073784095 7932603295495 :=
  .step 976881 row34_1783 row34_1787 (by decide +kernel)

private theorem row34_1789 : Good 34 4 17 501541157857 8345826155645 :=
  .step 978714 row34_1784 row34_1788 (by decide +kernel)

private theorem row34_1790 : Good 34 4 18 496256647670 8752580447771 :=
  .step 980472 row34_1782 row34_1789 (by decide +kernel)

private theorem row34_1791 : Good 34 3 16 419707553326 6550381452712 :=
  .step 976486 (.zero _ _) row34_1785 (by decide +kernel)

private theorem row34_1792 : Good 34 4 16 485352082359 7588087154269 :=
  .step 976810 row34_1791 row34_1620 (by decide +kernel)

private theorem row34_1793 : Good 34 3 15 440882185848 6444153756260 :=
  .step 974350 (.zero _ _) row34_1605 (by decide +kernel)

private theorem row34_1794 : Good 34 4 1 942477361965 895708824354 :=
  .step 862340 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1795 : Good 34 4 2 890758914955 1698888754116 :=
  .step 906486 (.zero _ _) row34_1794 (by decide +kernel)

private theorem row34_1796 : Good 34 4 3 842684455745 2417442601398 :=
  .step 922565 (.zero _ _) row34_1795 (by decide +kernel)

private theorem row34_1797 : Good 34 4 4 797672751751 3058362745235 :=
  .step 932708 (.zero _ _) row34_1796 (by decide +kernel)

private theorem row34_1798 : Good 34 4 5 755385105898 3627989716923 :=
  .step 940159 (.zero _ _) row34_1797 (by decide +kernel)

private theorem row34_1799 : Good 34 4 6 715580053017 4132152576064 :=
  .step 946164 (.zero _ _) row34_1798 (by decide +kernel)

private theorem row34_1800 : Good 34 4 7 678055755907 4576166515922 :=
  .step 951041 (.zero _ _) row34_1799 (by decide +kernel)

private theorem row34_1801 : Good 34 4 8 642648947063 4964976130068 :=
  .step 955286 (.zero _ _) row34_1800 (by decide +kernel)

private theorem row34_1802 : Good 34 4 9 609213820364 5303128920903 :=
  .step 958988 (.zero _ _) row34_1801 (by decide +kernel)

private theorem row34_1803 : Good 34 4 10 577620815516 5594830393571 :=
  .step 962273 (.zero _ _) row34_1802 (by decide +kernel)

private theorem row34_1804 : Good 34 4 11 547753026625 5843971167567 :=
  .step 965224 (.zero _ _) row34_1803 (by decide +kernel)

private theorem row34_1805 : Good 34 4 12 519504084832 6054153746053 :=
  .step 967906 (.zero _ _) row34_1804 (by decide +kernel)

private theorem row34_1806 : Good 34 4 13 492777506952 6228727933341 :=
  .step 970407 (.zero _ _) row34_1805 (by decide +kernel)

private theorem row34_1807 : Good 34 4 14 467481917632 6370766918532 :=
  .step 972672 (.zero _ _) row34_1806 (by decide +kernel)

private theorem row34_1808 : Good 34 4 15 466119277064 6817792641262 :=
  .step 974775 row34_1793 row34_1807 (by decide +kernel)

private theorem row34_1809 : Good 34 4 14 467251217960 6367575673494 :=
  .step 972589 (.zero _ _) row34_1647 (by decide +kernel)

private theorem row34_1810 : Good 34 4 13 492402485233 6223914650057 :=
  .step 970274 (.zero _ _) row34_1659 (by decide +kernel)

private theorem row34_1811 : Good 34 4 1 941805464513 894951603213 :=
  .step 851776 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1812 : Good 34 4 2 890030499233 1697369487736 :=
  .step 904756 (.zero _ _) row34_1811 (by decide +kernel)

private theorem row34_1813 : Good 34 4 3 841948216993 2415198224692 :=
  .step 921609 (.zero _ _) row34_1812 (by decide +kernel)

private theorem row34_1814 : Good 34 4 4 796945558252 3055443344796 :=
  .step 932045 (.zero _ _) row34_1813 (by decide +kernel)

private theorem row34_1815 : Good 34 4 5 754674791610 3624449626743 :=
  .step 939650 (.zero _ _) row34_1814 (by decide +kernel)

private theorem row34_1816 : Good 34 4 6 714890757986 4128046976329 :=
  .step 945752 (.zero _ _) row34_1815 (by decide +kernel)

private theorem row34_1817 : Good 34 4 7 677389604164 4571549419275 :=
  .step 950693 (.zero _ _) row34_1816 (by decide +kernel)

private theorem row34_1818 : Good 34 4 8 642007084255 4959900115203 :=
  .step 954987 (.zero _ _) row34_1817 (by decide +kernel)

private theorem row34_1819 : Good 34 4 9 608596665770 5297643814546 :=
  .step 958725 (.zero _ _) row34_1818 (by decide +kernel)

private theorem row34_1820 : Good 34 4 10 577028325007 5588982970840 :=
  .step 962037 (.zero _ _) row34_1819 (by decide +kernel)

private theorem row34_1821 : Good 34 4 11 547184956984 5837806166114 :=
  .step 965012 (.zero _ _) row34_1820 (by decide +kernel)

private theorem row34_1822 : Good 34 4 12 518959946451 6047712488413 :=
  .step 967712 (.zero _ _) row34_1821 (by decide +kernel)

private theorem row34_1823 : Good 34 4 11 546581400389 5831296331416 :=
  .step 964851 (.zero _ _) row34_1680 (by decide +kernel)

private theorem row34_1824 : Good 34 4 1 940610594357 893695846444 :=
  .step 833580 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1825 : Good 34 4 2 888801365271 1694900009076 :=
  .step 902909 (.zero _ _) row34_1824 (by decide +kernel)

private theorem row34_1826 : Good 34 4 3 840736691925 2411598229646 :=
  .step 920620 (.zero _ _) row34_1825 (by decide +kernel)

private theorem row34_1827 : Good 34 4 4 795767780901 3050805990154 :=
  .step 931366 (.zero _ _) row34_1826 (by decide +kernel)

private theorem row34_1828 : Good 34 4 5 753537439241 3618869266665 :=
  .step 939132 (.zero _ _) row34_1827 (by decide +kernel)

private theorem row34_1829 : Good 34 4 6 713796724671 4121615577402 :=
  .step 945334 (.zero _ _) row34_1828 (by decide +kernel)

private theorem row34_1830 : Good 34 4 7 676339856957 4564355224617 :=
  .step 950342 (.zero _ _) row34_1829 (by decide +kernel)

private theorem row34_1831 : Good 34 4 8 641001542608 4952026338411 :=
  .step 954684 (.zero _ _) row34_1830 (by decide +kernel)

private theorem row34_1832 : Good 34 4 9 607634677168 5289168957405 :=
  .step 958459 (.zero _ _) row34_1831 (by decide +kernel)

private theorem row34_1833 : Good 34 4 10 576108871834 5579980520460 :=
  .step 961800 (.zero _ _) row34_1832 (by decide +kernel)

private theorem row34_1834 : Good 34 4 1 939317461006 892405865362 :=
  .step 814695 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1835 : Good 34 4 2 887526775458 1692408206620 :=
  .step 901937 (.zero _ _) row34_1834 (by decide +kernel)

private theorem row34_1836 : Good 34 4 3 839505915097 2408008222609 :=
  .step 920111 (.zero _ _) row34_1835 (by decide +kernel)

private theorem row34_1837 : Good 34 4 4 794587086241 3046221964302 :=
  .step 931021 (.zero _ _) row34_1836 (by decide +kernel)

private theorem row34_1838 : Good 34 4 5 752408259854 3613391207850 :=
  .step 938870 (.zero _ _) row34_1837 (by decide +kernel)

private theorem row34_1839 : Good 34 4 6 712714488354 4115313476097 :=
  .step 945017 (.zero _ _) row34_1838 (by decide +kernel)

private theorem row34_1840 : Good 34 4 7 675307810221 4557339642225 :=
  .step 950165 (.zero _ _) row34_1839 (by decide +kernel)

private theorem row34_1841 : Good 34 4 8 640018059519 4944380042662 :=
  .step 954531 (.zero _ _) row34_1840 (by decide +kernel)

private theorem row34_1842 : Good 34 4 9 606697972653 5280969128845 :=
  .step 958325 (.zero _ _) row34_1841 (by decide +kernel)

private theorem row34_1843 : Good 34 5 1 943456126647 896931829248 :=
  .step 878178 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1844 : Good 34 5 2 891893742352 1701396897486 :=
  .step 910388 (.zero _ _) row34_1843 (by decide +kernel)

private theorem row34_1845 : Good 34 5 3 843869135405 2421202721372 :=
  .step 924821 (.zero _ _) row34_1844 (by decide +kernel)

private theorem row34_1846 : Good 34 5 4 798866907321 3063307547795 :=
  .step 934301 (.zero _ _) row34_1845 (by decide +kernel)

private theorem row34_1847 : Good 34 5 5 756568530005 3634037647124 :=
  .step 941393 (.zero _ _) row34_1846 (by decide +kernel)

private theorem row34_1848 : Good 34 5 6 716741151443 4139216041891 :=
  .step 947168 (.zero _ _) row34_1847 (by decide +kernel)

private theorem row34_1849 : Good 34 5 7 679190873714 4584179090552 :=
  .step 951974 (.zero _ _) row34_1848 (by decide +kernel)

private theorem row34_1850 : Good 34 5 8 643750670222 4973829997240 :=
  .step 956022 (.zero _ _) row34_1849 (by decide +kernel)

private theorem row34_1851 : Good 34 5 9 641824163741 5599370862653 :=
  .step 959637 row34_1842 row34_1850 (by decide +kernel)

private theorem row34_1852 : Good 34 5 10 638418204019 6205791950402 :=
  .step 962853 row34_1833 row34_1851 (by decide +kernel)

private theorem row34_1853 : Good 34 5 11 633671927351 6790434174920 :=
  .step 965749 row34_1823 row34_1852 (by decide +kernel)

private theorem row34_1854 : Good 34 5 12 627759007832 7351556666851 :=
  .step 968433 row34_1822 row34_1853 (by decide +kernel)

private theorem row34_1855 : Good 34 5 13 620798412181 7887351368747 :=
  .step 970848 row34_1810 row34_1854 (by decide +kernel)

private theorem row34_1856 : Good 34 5 14 612919558670 8396595793291 :=
  .step 973080 row34_1809 row34_1855 (by decide +kernel)

private theorem row34_1857 : Good 34 5 15 605402390109 8895827793375 :=
  .step 975193 row34_1808 row34_1856 (by decide +kernel)

private theorem row34_1858 : Good 34 5 16 599266564710 9402398459238 :=
  .step 977130 row34_1792 row34_1857 (by decide +kernel)

private theorem row34_1859 : Good 34 5 17 594280737112 9916436851356 :=
  .step 978981 row34_1789 row34_1858 (by decide +kernel)

private theorem row34_1860 : Good 34 5 18 589287951979 10420512006459 :=
  .step 980692 row34_1790 row34_1859 (by decide +kernel)

private theorem row34_1861 : Good 34 5 19 585389298445 10935498529712 :=
  .step 982340 row34_1780 row34_1860 (by decide +kernel)

private theorem row34_1862 : Good 34 5 20 582606685016 11465088303040 :=
  .step 983902 row34_1775 row34_1861 (by decide +kernel)

private theorem row34_1863 : Good 34 5 21 579794903075 11988554207980 :=
  .step 985386 row34_1776 row34_1862 (by decide +kernel)

private theorem row34_1864 : Good 34 5 22 577005244279 12506933096685 :=
  .step 986774 row34_1777 row34_1863 (by decide +kernel)

private theorem row34_1865 : Good 34 5 23 575355702461 13045972373442 :=
  .step 988125 row34_1759 row34_1864 (by decide +kernel)

private theorem row34_1866 : Good 34 5 24 573867740062 13585610079447 :=
  .step 989418 row34_1748 row34_1865 (by decide +kernel)

private theorem row34_1867 : Good 34 5 25 572375062427 14122173080005 :=
  .step 990657 row34_1749 row34_1866 (by decide +kernel)

private theorem row34_1868 : Good 34 5 26 572018325677 14685278264902 :=
  .step 991848 row34_1737 row34_1867 (by decide +kernel)

private theorem row34_1869 : Good 34 5 27 571588491239 15245703804647 :=
  .step 992993 row34_1738 row34_1868 (by decide +kernel)

private theorem row34_1870 : Good 34 5 28 571128335344 15804429607191 :=
  .step 994096 row34_1739 row34_1869 (by decide +kernel)

private theorem row34_1871 : Good 34 1 25 263480047311 6471769477611 :=
  .step 990454 (.zero _ _) row34_1742 (by decide +kernel)

private theorem row34_1872 : Good 34 2 25 451280627898 11111408472042 :=
  .step 990500 row34_1871 row34_1745 (by decide +kernel)

private theorem row34_1873 : Good 34 1 24 277412819310 6537179629370 :=
  .step 989183 (.zero _ _) row34_1743 (by decide +kernel)

private theorem row34_1874 : Good 34 2 24 446813626402 10552582077978 :=
  .step 989230 row34_1873 row34_1376 (by decide +kernel)

private theorem row34_1875 : Good 34 3 24 515722423976 12194242728789 :=
  .step 989300 row34_1874 row34_1401 (by decide +kernel)

private theorem row34_1876 : Good 34 3 25 512471130238 12629184750102 :=
  .step 990545 row34_1872 row34_1875 (by decide +kernel)

private theorem row34_1877 : Good 34 3 24 495531236543 11712079494533 :=
  .step 989277 row34_1874 row34_1752 (by decide +kernel)

private theorem row34_1878 : Good 34 4 24 541918843935 12820382411584 :=
  .step 989347 row34_1877 row34_1759 (by decide +kernel)

private theorem row34_1879 : Good 34 4 25 540433177131 13325257431595 :=
  .step 990590 row34_1876 row34_1878 (by decide +kernel)

private theorem row34_1880 : Good 34 1 22 307395387059 6630724550125 :=
  .step 986413 (.zero _ _) row34_1266 (by decide +kernel)

private theorem row34_1881 : Good 34 1 23 291845094358 6586166617620 :=
  .step 987780 (.zero _ _) row34_1880 (by decide +kernel)

private theorem row34_1882 : Good 34 2 22 432740144560 9351196956094 :=
  .step 986517 row34_1880 row34_1403 (by decide +kernel)

private theorem row34_1883 : Good 34 2 23 425613162715 9621746818039 :=
  .step 987855 row34_1881 row34_1882 (by decide +kernel)

private theorem row34_1884 : Good 34 3 23 476101630542 10772567711647 :=
  .step 987929 row34_1883 row34_1766 (by decide +kernel)

private theorem row34_1885 : Good 34 4 23 522244737301 11827671382412 :=
  .step 988027 row34_1884 row34_1777 (by decide +kernel)

private theorem row34_1886 : Good 34 1 22 307036415979 6622938761728 :=
  .step 986336 (.zero _ _) row34_1478 (by decide +kernel)

private theorem row34_1887 : Good 34 2 22 401013576755 8660784762358 :=
  .step 986439 row34_1886 row34_1764 (by decide +kernel)

private theorem row34_1888 : Good 34 3 22 459693678644 9938449375679 :=
  .step 986543 row34_1887 row34_1769 (by decide +kernel)

private theorem row34_1889 : Good 34 4 22 523735537758 11338147706558 :=
  .step 986646 row34_1888 row34_1776 (by decide +kernel)

private theorem row34_1890 : Good 34 1 21 322736317378 6640107526351 :=
  .step 984817 (.zero _ _) row34_1482 (by decide +kernel)

private theorem row34_1891 : Good 34 2 21 372815439345 7675637411227 :=
  .step 984954 row34_1890 row34_1771 (by decide +kernel)

private theorem row34_1892 : Good 34 2 20 358094245933 7013015839079 :=
  .step 983419 row34_1770 row34_1772 (by decide +kernel)

private theorem row34_1893 : Good 34 3 20 446486971247 8757807373658 :=
  .step 983590 row34_1892 row34_1489 (by decide +kernel)

private theorem row34_1894 : Good 34 3 21 442750465364 9126441698147 :=
  .step 985089 row34_1891 row34_1893 (by decide +kernel)

private theorem row34_1895 : Good 34 2 19 358937820538 6670784396099 :=
  .step 981801 (.zero _ _) row34_1422 (by decide +kernel)

private theorem row34_1896 : Good 34 2 20 340703196257 6670714817939 :=
  .step 983390 (.zero _ _) row34_1895 (by decide +kernel)

private theorem row34_1897 : Good 34 3 20 427978773491 8391687472468 :=
  .step 983562 row34_1896 row34_1779 (by decide +kernel)

private theorem row34_1898 : Good 34 2 19 358516377578 6662922345054 :=
  .step 981740 (.zero _ _) row34_1490 (by decide +kernel)

private theorem row34_1899 : Good 34 3 19 414204642701 7705546938659 :=
  .step 981952 row34_1898 row34_1553 (by decide +kernel)

private theorem row34_1900 : Good 34 4 19 511684773258 9539713458309 :=
  .step 982132 row34_1899 row34_1578 (by decide +kernel)

private theorem row34_1901 : Good 34 4 20 507433660949 9966684163907 :=
  .step 983704 row34_1897 row34_1900 (by decide +kernel)

private theorem row34_1902 : Good 34 4 21 504153370943 10405494554232 :=
  .step 985197 row34_1894 row34_1901 (by decide +kernel)

private theorem row34_1903 : Good 34 4 20 509264324774 10003075146804 :=
  .step 983732 row34_1893 row34_1780 (by decide +kernel)

private theorem row34_1904 : Good 34 2 19 358182056538 6656695034715 :=
  .step 981710 (.zero _ _) row34_1552 (by decide +kernel)

private theorem row34_1905 : Good 34 3 19 395795570713 7360520358833 :=
  .step 981922 row34_1904 row34_1782 (by decide +kernel)

private theorem row34_1906 : Good 34 3 18 378487044716 6658080102519 :=
  .step 980218 (.zero _ _) row34_1579 (by decide +kernel)

private theorem row34_1907 : Good 34 4 18 495271957926 8734989852171 :=
  .step 980440 row34_1906 row34_1789 (by decide +kernel)

private theorem row34_1908 : Good 34 4 19 490212105386 9134569149292 :=
  .step 982102 row34_1905 row34_1907 (by decide +kernel)

private theorem row34_1909 : Good 34 3 17 398486662393 6614322892090 :=
  .step 978377 (.zero _ _) row34_1582 (by decide +kernel)

private theorem row34_1910 : Good 34 4 17 480919024200 7998296017778 :=
  .step 978680 row34_1909 row34_1792 (by decide +kernel)

private theorem row34_1911 : Good 34 5 17 593228428584 9898542963040 :=
  .step 978948 row34_1910 row34_1858 (by decide +kernel)

private theorem row34_1912 : Good 34 5 18 588238937878 10401632482420 :=
  .step 980661 row34_1907 row34_1911 (by decide +kernel)

private theorem row34_1913 : Good 34 5 19 583253818835 10894951814240 :=
  .step 982310 row34_1908 row34_1912 (by decide +kernel)

private theorem row34_1914 : Good 34 5 20 579496787539 11402933505473 :=
  .step 983874 row34_1903 row34_1913 (by decide +kernel)

private theorem row34_1915 : Good 34 5 21 575676380870 11902150164402 :=
  .step 985332 row34_1902 row34_1914 (by decide +kernel)

private theorem row34_1916 : Good 34 5 22 573046226650 12419931470533 :=
  .step 986748 row34_1889 row34_1915 (by decide +kernel)

private theorem row34_1917 : Good 34 5 23 570477110768 12933896345187 :=
  .step 988101 row34_1885 row34_1916 (by decide +kernel)

private theorem row34_1918 : Good 34 5 24 569034663763 13469757206504 :=
  .step 989394 row34_1878 row34_1917 (by decide +kernel)

private theorem row34_1919 : Good 34 5 25 567591752208 14002739852012 :=
  .step 990635 row34_1879 row34_1918 (by decide +kernel)

private theorem row34_1920 : Good 34 4 23 521326382605 11806647059066 :=
  .step 988002 row34_1884 row34_1889 (by decide +kernel)

private theorem row34_1921 : Good 34 1 22 306875953148 6619464436951 :=
  .step 986310 (.zero _ _) row34_1763 (by decide +kernel)

private theorem row34_1922 : Good 34 2 22 385232941761 8317898570886 :=
  .step 986413 row34_1921 row34_1768 (by decide +kernel)

private theorem row34_1923 : Good 34 3 22 439837274559 9505604360484 :=
  .step 986517 row34_1922 row34_1894 (by decide +kernel)

private theorem row34_1924 : Good 34 4 22 500896163763 10838308739326 :=
  .step 986620 row34_1923 row34_1902 (by decide +kernel)

private theorem row34_1925 : Good 34 2 20 340302161171 6662834640033 :=
  .step 983333 (.zero _ _) row34_1898 (by decide +kernel)

private theorem row34_1926 : Good 34 3 20 410450693298 8045365370554 :=
  .step 983505 row34_1925 row34_1899 (by decide +kernel)

private theorem row34_1927 : Good 34 4 20 486161210464 9544161135154 :=
  .step 983675 row34_1926 row34_1908 (by decide +kernel)

private theorem row34_1928 : Good 34 2 18 376739961019 6627253199920 :=
  .step 979994 (.zero _ _) row34_1524 (by decide +kernel)

private theorem row34_1929 : Good 34 2 19 357569317080 6645294055300 :=
  .step 981680 (.zero _ _) row34_1928 (by decide +kernel)

private theorem row34_1930 : Good 34 3 19 377422850414 7016535628346 :=
  .step 981891 row34_1929 row34_1906 (by decide +kernel)

private theorem row34_1931 : Good 34 3 18 378343497610 6655537724523 :=
  .step 980186 (.zero _ _) row34_1784 (by decide +kernel)

private theorem row34_1932 : Good 34 4 18 475692983678 8385600073580 :=
  .step 980409 row34_1931 row34_1910 (by decide +kernel)

private theorem row34_1933 : Good 34 4 19 470694342151 8766873611810 :=
  .step 982072 row34_1930 row34_1932 (by decide +kernel)

private theorem row34_1934 : Good 34 3 18 378179463436 6652635677694 :=
  .step 980154 (.zero _ _) row34_1909 (by decide +kernel)

private theorem row34_1935 : Good 34 3 16 419434327907 6546100402615 :=
  .step 976450 (.zero _ _) row34_1585 (by decide +kernel)

private theorem row34_1936 : Good 34 3 17 398021366390 6606566984722 :=
  .step 978309 (.zero _ _) row34_1935 (by decide +kernel)

private theorem row34_1937 : Good 34 3 16 419045292507 6540012435124 :=
  .step 976377 (.zero _ _) row34_1604 (by decide +kernel)

private theorem row34_1938 : Good 34 4 16 463712388240 7245457551275 :=
  .step 976738 row34_1937 row34_1808 (by decide +kernel)

private theorem row34_1939 : Good 34 4 17 460359718782 7652381926854 :=
  .step 978613 row34_1936 row34_1938 (by decide +kernel)

private theorem row34_1940 : Good 34 4 18 456172651331 8037786313258 :=
  .step 980377 row34_1934 row34_1939 (by decide +kernel)

private theorem row34_1941 : Good 34 3 16 418331219917 6528852354753 :=
  .step 976341 (.zero _ _) row34_1793 (by decide +kernel)

private theorem row34_1942 : Good 34 4 15 443313262828 6479859147925 :=
  .step 974698 (.zero _ _) row34_1809 (by decide +kernel)

private theorem row34_1943 : Good 34 4 16 442035888427 6902787345291 :=
  .step 976702 row34_1941 row34_1942 (by decide +kernel)

private theorem row34_1944 : Good 34 4 14 467123089498 6365806923806 :=
  .step 972548 (.zero _ _) row34_1810 (by decide +kernel)

private theorem row34_1945 : Good 34 4 15 443190813339 6478047650527 :=
  .step 974660 (.zero _ _) row34_1944 (by decide +kernel)

private theorem row34_1946 : Good 34 4 12 518791487564 6045726097030 :=
  .step 967663 (.zero _ _) row34_1670 (by decide +kernel)

private theorem row34_1947 : Good 34 4 13 492095751111 6219992361972 :=
  .step 970184 (.zero _ _) row34_1946 (by decide +kernel)

private theorem row34_1948 : Good 34 4 14 466830057218 6361770323433 :=
  .step 972465 (.zero _ _) row34_1947 (by decide +kernel)

private theorem row34_1949 : Good 34 4 1 941317856583 894428339280 :=
  .step 844261 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1950 : Good 34 4 2 889520571859 1696333712455 :=
  .step 903848 (.zero _ _) row34_1949 (by decide +kernel)

private theorem row34_1951 : Good 34 4 3 841441655948 2413681803623 :=
  .step 921119 (.zero _ _) row34_1950 (by decide +kernel)

private theorem row34_1952 : Good 34 4 4 796450675302 3053483862753 :=
  .step 931708 (.zero _ _) row34_1951 (by decide +kernel)

private theorem row34_1953 : Good 34 4 5 754195171013 3622085793865 :=
  .step 939392 (.zero _ _) row34_1952 (by decide +kernel)

private theorem row34_1954 : Good 34 4 6 714428136513 4125317166842 :=
  .step 945544 (.zero _ _) row34_1953 (by decide +kernel)

private theorem row34_1955 : Good 34 4 7 676944712646 4568490615679 :=
  .step 950518 (.zero _ _) row34_1954 (by decide +kernel)

private theorem row34_1956 : Good 34 4 8 641580131362 4956547456964 :=
  .step 954836 (.zero _ _) row34_1955 (by decide +kernel)

private theorem row34_1957 : Good 34 4 9 608187540407 5294030466367 :=
  .step 958592 (.zero _ _) row34_1956 (by decide +kernel)

private theorem row34_1958 : Good 34 4 10 576636752095 5585140361538 :=
  .step 961919 (.zero _ _) row34_1957 (by decide +kernel)

private theorem row34_1959 : Good 34 4 11 546810499781 5833763342076 :=
  .step 964905 (.zero _ _) row34_1958 (by decide +kernel)

private theorem row34_1960 : Good 34 4 12 518602095272 6043496499613 :=
  .step 967614 (.zero _ _) row34_1959 (by decide +kernel)

private theorem row34_1961 : Good 34 4 13 491913782206 6217670641642 :=
  .step 970095 (.zero _ _) row34_1960 (by decide +kernel)

private theorem row34_1962 : Good 34 4 12 518383460188 6040926844369 :=
  .step 967565 (.zero _ _) row34_1823 (by decide +kernel)

private theorem row34_1963 : Good 34 4 10 575217073265 5571298729914 :=
  .step 961681 (.zero _ _) row34_1842 (by decide +kernel)

private theorem row34_1964 : Good 34 4 11 545457965201 5819246615008 :=
  .step 964690 (.zero _ _) row34_1963 (by decide +kernel)

private theorem row34_1965 : Good 34 4 9 605674636014 5272039461307 :=
  .step 958258 (.zero _ _) row34_1697 (by decide +kernel)

private theorem row34_1966 : Good 34 4 10 574244977284 5561862400529 :=
  .step 961621 (.zero _ _) row34_1965 (by decide +kernel)

private theorem row34_1967 : Good 34 5 1 943221830661 896621769192 :=
  .step 874337 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_1968 : Good 34 5 2 891612604430 1700755021320 :=
  .step 909275 (.zero _ _) row34_1967 (by decide +kernel)

private theorem row34_1969 : Good 34 5 3 843570794829 2420234126444 :=
  .step 924163 (.zero _ _) row34_1968 (by decide +kernel)

private theorem row34_1970 : Good 34 5 4 798563134307 3062027660518 :=
  .step 933833 (.zero _ _) row34_1969 (by decide +kernel)

private theorem row34_1971 : Good 34 5 5 756265309641 3632466100192 :=
  .step 941028 (.zero _ _) row34_1970 (by decide +kernel)

private theorem row34_1972 : Good 34 5 6 716442023527 4137374695856 :=
  .step 946870 (.zero _ _) row34_1971 (by decide +kernel)

private theorem row34_1973 : Good 34 5 7 678898036858 4582090770535 :=
  .step 951723 (.zero _ _) row34_1972 (by decide +kernel)

private theorem row34_1974 : Good 34 5 8 643465420434 4971516939525 :=
  .step 955803 (.zero _ _) row34_1973 (by decide +kernel)

private theorem row34_1975 : Good 34 5 9 610002898681 5310223311373 :=
  .step 959444 (.zero _ _) row34_1974 (by decide +kernel)

private theorem row34_1976 : Good 34 5 10 608149284576 5901030288717 :=
  .step 962680 row34_1966 row34_1975 (by decide +kernel)

private theorem row34_1977 : Good 34 5 11 604908797955 6472540587422 :=
  .step 965593 row34_1964 row34_1976 (by decide +kernel)

private theorem row34_1978 : Good 34 5 12 600448156472 7022802440971 :=
  .step 968290 row34_1962 row34_1977 (by decide +kernel)

private theorem row34_1979 : Good 34 5 13 594866152836 7549599167388 :=
  .step 970717 row34_1961 row34_1978 (by decide +kernel)

private theorem row34_1980 : Good 34 5 14 588295549923 8051546192701 :=
  .step 972958 row34_1948 row34_1979 (by decide +kernel)

private theorem row34_1981 : Good 34 5 15 580864387760 8527685723988 :=
  .step 975080 row34_1945 row34_1980 (by decide +kernel)

private theorem row34_1982 : Good 34 5 16 573768063155 8994579045120 :=
  .step 977023 row34_1943 row34_1981 (by decide +kernel)

private theorem row34_1983 : Good 34 5 17 567981550850 9469712124460 :=
  .step 978881 row34_1939 row34_1982 (by decide +kernel)

private theorem row34_1984 : Good 34 5 18 562286128417 9935067008540 :=
  .step 980598 row34_1940 row34_1983 (by decide +kernel)

private theorem row34_1985 : Good 34 5 19 557627995767 10408811065896 :=
  .step 982251 row34_1933 row34_1984 (by decide +kernel)

private theorem row34_1986 : Good 34 5 20 553998862755 10893857253166 :=
  .step 983817 row34_1927 row34_1985 (by decide +kernel)

private theorem row34_1987 : Good 34 5 21 551471302795 11394788393904 :=
  .step 985305 row34_1902 row34_1986 (by decide +kernel)

private theorem row34_1988 : Good 34 5 22 548910242809 11889973620486 :=
  .step 986723 row34_1924 row34_1987 (by decide +kernel)

private theorem row34_1989 : Good 34 5 23 547515247571 12406828167874 :=
  .step 988076 row34_1920 row34_1988 (by decide +kernel)

private theorem row34_1990 : Good 34 1 21 322183283791 6628717055582 :=
  .step 984790 (.zero _ _) row34_1770 (by decide +kernel)

private theorem row34_1991 : Good 34 2 21 339763722997 6991922483913 :=
  .step 984899 row34_1990 row34_1896 (by decide +kernel)

private theorem row34_1992 : Good 34 3 21 423504410059 8726574136911 :=
  .step 985035 row34_1991 row34_1897 (by decide +kernel)

private theorem row34_1993 : Good 34 4 21 482983602717 9963932576303 :=
  .step 985170 row34_1992 row34_1927 (by decide +kernel)

private theorem row34_1994 : Good 34 5 21 550397734736 11372305012711 :=
  .step 985278 row34_1993 row34_1986 (by decide +kernel)

private theorem row34_1995 : Good 34 5 22 547890976148 11867612004137 :=
  .step 986697 row34_1924 row34_1994 (by decide +kernel)

private theorem row34_1996 : Good 34 2 20 339984315704 6656598119150 :=
  .step 983304 (.zero _ _) row34_1904 (by decide +kernel)

private theorem row34_1997 : Good 34 3 20 392960503646 7700165188534 :=
  .step 983476 row34_1996 row34_1905 (by decide +kernel)

private theorem row34_1998 : Good 34 4 20 466746316261 9159088300389 :=
  .step 983647 row34_1997 row34_1933 (by decide +kernel)

private theorem row34_1999 : Good 34 3 19 358938378556 6670794817604 :=
  .step 981831 (.zero _ _) row34_1934 (by decide +kernel)

private theorem row34_2000 : Good 34 3 17 398281349733 6610898352869 :=
  .step 978343 (.zero _ _) row34_1791 (by decide +kernel)

private theorem row34_2001 : Good 34 3 18 377983984776 6649181113986 :=
  .step 980122 (.zero _ _) row34_2000 (by decide +kernel)

private theorem row34_2002 : Good 34 4 18 456162561715 8037606631576 :=
  .step 980345 row34_2001 row34_1939 (by decide +kernel)

private theorem row34_2003 : Good 34 4 19 451216837046 8400456724396 :=
  .step 982012 row34_1999 row34_2002 (by decide +kernel)

private theorem row34_2004 : Good 34 3 18 377736622277 6644814459061 :=
  .step 980090 (.zero _ _) row34_1936 (by decide +kernel)

private theorem row34_2005 : Good 34 3 17 397651486467 6600412008330 :=
  .step 978275 (.zero _ _) row34_1937 (by decide +kernel)

private theorem row34_2006 : Good 34 4 17 439770496700 7306480057252 :=
  .step 978546 row34_2005 row34_1943 (by decide +kernel)

private theorem row34_2007 : Good 34 4 18 436609687470 7689703278479 :=
  .step 980313 row34_2004 row34_2006 (by decide +kernel)

private theorem row34_2008 : Good 34 4 17 439770569195 7306481274228 :=
  .step 978579 row34_2005 row34_1943 (by decide +kernel)

private theorem row34_2009 : Good 34 4 16 420528919676 6563294605673 :=
  .step 976666 (.zero _ _) row34_1945 (by decide +kernel)

private theorem row34_2010 : Good 34 4 13 492256716358 6222049199708 :=
  .step 970229 (.zero _ _) row34_1822 (by decide +kernel)

private theorem row34_2011 : Good 34 4 14 466983793495 6363886680447 :=
  .step 972507 (.zero _ _) row34_2010 (by decide +kernel)

private theorem row34_2012 : Good 34 4 15 443057745609 6476081620366 :=
  .step 974621 (.zero _ _) row34_2011 (by decide +kernel)

private theorem row34_2013 : Good 34 4 14 466656420951 6359383369244 :=
  .step 972424 (.zero _ _) row34_1961 (by decide +kernel)

private theorem row34_2014 : Good 34 4 13 491705224682 6215013702528 :=
  .step 970050 (.zero _ _) row34_1962 (by decide +kernel)

private theorem row34_2015 : Good 34 4 11 546306790001 5828344528600 :=
  .step 964798 (.zero _ _) row34_1833 (by decide +kernel)

private theorem row34_2016 : Good 34 4 12 518121663122 6037854942892 :=
  .step 967516 (.zero _ _) row34_2015 (by decide +kernel)

private theorem row34_2017 : Good 34 4 11 544534583988 5809375448806 :=
  .step 964636 (.zero _ _) row34_1966 (by decide +kernel)

private theorem row34_2018 : Good 34 5 1 943135027356 896510057663 :=
  .step 872922 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_2019 : Good 34 5 2 891510048923 1700524637802 :=
  .step 908893 (.zero _ _) row34_2018 (by decide +kernel)

private theorem row34_2020 : Good 34 5 3 843462796131 2419887481477 :=
  .step 923940 (.zero _ _) row34_2019 (by decide +kernel)

private theorem row34_2021 : Good 34 5 4 798453688728 3061570584648 :=
  .step 933675 (.zero _ _) row34_2020 (by decide +kernel)

private theorem row34_2022 : Good 34 5 5 756156467923 3631906027425 :=
  .step 940906 (.zero _ _) row34_2021 (by decide +kernel)

private theorem row34_2023 : Good 34 5 6 716334929037 4136719436856 :=
  .step 946770 (.zero _ _) row34_2022 (by decide +kernel)

private theorem row34_2024 : Good 34 5 7 678793377285 4581348311017 :=
  .step 951638 (.zero _ _) row34_2023 (by decide +kernel)

private theorem row34_2025 : Good 34 5 8 643363658450 4970695565485 :=
  .step 955730 (.zero _ _) row34_2024 (by decide +kernel)

private theorem row34_2026 : Good 34 5 9 609904279777 5309330689706 :=
  .step 959379 (.zero _ _) row34_2025 (by decide +kernel)

private theorem row34_2027 : Good 34 5 10 578286341247 5601461517829 :=
  .step 962622 (.zero _ _) row34_2026 (by decide +kernel)

private theorem row34_2028 : Good 34 5 11 576541638714 6160074865552 :=
  .step 965541 row34_2017 row34_2027 (by decide +kernel)

private theorem row34_2029 : Good 34 5 12 573529771602 6699772172738 :=
  .step 968242 row34_2016 row34_2028 (by decide +kernel)

private theorem row34_2030 : Good 34 5 13 569321293315 7217842689897 :=
  .step 970673 row34_2014 row34_2029 (by decide +kernel)

private theorem row34_2031 : Good 34 5 14 564052489432 7712737532056 :=
  .step 972917 row34_2013 row34_2030 (by decide +kernel)

private theorem row34_2032 : Good 34 5 15 557855828797 8183360498500 :=
  .step 975042 row34_2012 row34_2031 (by decide +kernel)

private theorem row34_2033 : Good 34 5 16 550836020503 8628673341223 :=
  .step 976988 row34_2009 row34_2032 (by decide +kernel)

private theorem row34_2034 : Good 34 5 17 545168869947 9083076762499 :=
  .step 978848 row34_2008 row34_2033 (by decide +kernel)

private theorem row34_2035 : Good 34 5 18 539638813257 9528760622827 :=
  .step 980566 row34_2007 row34_2034 (by decide +kernel)

private theorem row34_2036 : Good 34 5 19 535141758974 9983051579488 :=
  .step 982221 row34_2003 row34_2035 (by decide +kernel)

private theorem row34_2037 : Good 34 5 20 531668497041 10448831388544 :=
  .step 983789 row34_1998 row34_2036 (by decide +kernel)

private theorem row34_2038 : Good 34 3 17 396973165510 6589138076548 :=
  .step 978241 (.zero _ _) row34_1941 (by decide +kernel)

private theorem row34_2039 : Good 34 4 17 419326588050 6963492792183 :=
  .step 978512 row34_2038 row34_2009 (by decide +kernel)

private theorem row34_2040 : Good 34 4 16 420401863767 6561291535444 :=
  .step 976630 (.zero _ _) row34_2012 (by decide +kernel)

private theorem row34_2041 : Good 34 4 15 442911001243 6473916341226 :=
  .step 974583 (.zero _ _) row34_1948 (by decide +kernel)

private theorem row34_2042 : Good 34 4 14 466457537350 6356653184161 :=
  .step 972382 (.zero _ _) row34_2014 (by decide +kernel)

private theorem row34_2043 : Good 34 4 13 491455727462 6211840019668 :=
  .step 970005 (.zero _ _) row34_2016 (by decide +kernel)

private theorem row34_2044 : Good 34 4 10 575741920297 5576403981405 :=
  .step 961740 (.zero _ _) row34_1689 (by decide +kernel)

private theorem row34_2045 : Good 34 4 11 545957240028 5824593948786 :=
  .step 964744 (.zero _ _) row34_2044 (by decide +kernel)

private theorem row34_2046 : Good 34 4 12 517788794180 6033955530240 :=
  .step 967467 (.zero _ _) row34_2045 (by decide +kernel)

private theorem row34_2047 : Good 34 5 1 943043089269 896393440952 :=
  .step 871428 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_2048 : Good 34 5 2 891402358648 1700284725811 :=
  .step 908506 (.zero _ _) row34_2047 (by decide +kernel)

private theorem row34_2049 : Good 34 5 3 843349887760 2419527189526 :=
  .step 923716 (.zero _ _) row34_2048 (by decide +kernel)

private theorem row34_2050 : Good 34 5 4 798339549403 3061096046846 :=
  .step 933516 (.zero _ _) row34_2049 (by decide +kernel)

private theorem row34_2051 : Good 34 5 5 756043138708 3631324992048 :=
  .step 940783 (.zero _ _) row34_2050 (by decide +kernel)

private theorem row34_2052 : Good 34 5 6 716223583749 4136040265818 :=
  .step 946670 (.zero _ _) row34_2051 (by decide +kernel)

private theorem row34_2053 : Good 34 5 7 678684727503 4580579595889 :=
  .step 951554 (.zero _ _) row34_2052 (by decide +kernel)

private theorem row34_2054 : Good 34 5 8 643258079826 4969845381706 :=
  .step 955656 (.zero _ _) row34_2053 (by decide +kernel)

private theorem row34_2055 : Good 34 5 9 609802076202 5308407557402 :=
  .step 959315 (.zero _ _) row34_2054 (by decide +kernel)

private theorem row34_2056 : Good 34 5 10 578187629900 5600473026272 :=
  .step 962564 (.zero _ _) row34_2055 (by decide +kernel)

private theorem row34_2057 : Good 34 5 11 576447939416 6159044403602 :=
  .step 965488 row34_2017 row34_2056 (by decide +kernel)

private theorem row34_2058 : Good 34 5 12 573423602572 6698499775212 :=
  .step 968195 row34_2046 row34_2057 (by decide +kernel)

private theorem row34_2059 : Good 34 5 13 569207567092 7216367504786 :=
  .step 970628 row34_2043 row34_2058 (by decide +kernel)

private theorem row34_2060 : Good 34 5 14 563934187216 7711086167586 :=
  .step 972877 row34_2042 row34_2059 (by decide +kernel)

private theorem row34_2061 : Good 34 5 15 557735840742 8181566825993 :=
  .step 975004 row34_2041 row34_2060 (by decide +kernel)

private theorem row34_2062 : Good 34 5 16 550715425693 8626751110983 :=
  .step 976952 row34_2040 row34_2061 (by decide +kernel)

private theorem row34_2063 : Good 34 5 17 544011046787 9063473993253 :=
  .step 978814 row34_2039 row34_2062 (by decide +kernel)

private theorem row34_2064 : Good 34 5 18 538539806004 9509062399732 :=
  .step 980535 row34_2007 row34_2063 (by decide +kernel)

private theorem row34_2065 : Good 34 5 19 534098517392 9963316020874 :=
  .step 982191 row34_2003 row34_2064 (by decide +kernel)

private theorem row34_2066 : Good 34 3 18 377384964919 6638613638349 :=
  .step 980058 (.zero _ _) row34_2005 (by decide +kernel)

private theorem row34_2067 : Good 34 4 18 417189474264 7344610375365 :=
  .step 980282 row34_2066 row34_2039 (by decide +kernel)

private theorem row34_2068 : Good 34 4 17 398943025313 6621951784292 :=
  .step 978478 (.zero _ _) row34_2040 (by decide +kernel)

private theorem row34_2069 : Good 34 4 16 420261831026 6559086574634 :=
  .step 976594 (.zero _ _) row34_2041 (by decide +kernel)

private theorem row34_2070 : Good 34 4 15 442745353783 6471475336389 :=
  .step 974544 (.zero _ _) row34_2013 (by decide +kernel)

private theorem row34_2071 : Good 34 4 14 466219841692 6353394795050 :=
  .step 972341 (.zero _ _) row34_2043 (by decide +kernel)

private theorem row34_2072 : Good 34 4 12 517313927351 6028401965868 :=
  .step 967418 (.zero _ _) row34_1964 (by decide +kernel)

private theorem row34_2073 : Good 34 4 13 490687219709 6202088086452 :=
  .step 969915 (.zero _ _) row34_2072 (by decide +kernel)

private theorem row34_2074 : Good 34 4 12 516436840184 6018161972076 :=
  .step 967369 (.zero _ _) row34_2017 (by decide +kernel)

private theorem row34_2075 : Good 34 5 1 942945287497 896271198110 :=
  .step 869844 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_2076 : Good 34 5 2 891288844387 1700033953968 :=
  .step 908114 (.zero _ _) row34_2075 (by decide +kernel)

private theorem row34_2077 : Good 34 5 3 843231319333 2419151053812 :=
  .step 923489 (.zero _ _) row34_2076 (by decide +kernel)

private theorem row34_2078 : Good 34 5 4 798220006105 3060601283946 :=
  .step 933356 (.zero _ _) row34_2077 (by decide +kernel)

private theorem row34_2079 : Good 34 5 5 755924649480 3630719727979 :=
  .step 940659 (.zero _ _) row34_2078 (by decide +kernel)

private theorem row34_2080 : Good 34 5 6 716107310793 4135333227654 :=
  .step 946569 (.zero _ _) row34_2079 (by decide +kernel)

private theorem row34_2081 : Good 34 5 7 678571371413 4579779722928 :=
  .step 951469 (.zero _ _) row34_2080 (by decide +kernel)

private theorem row34_2082 : Good 34 5 8 643148076162 4968961644380 :=
  .step 955583 (.zero _ _) row34_2081 (by decide +kernel)

private theorem row34_2083 : Good 34 5 9 609695645117 5307448255922 :=
  .step 959250 (.zero _ _) row34_2082 (by decide +kernel)

private theorem row34_2084 : Good 34 5 10 578084910626 5599446346726 :=
  .step 962506 (.zero _ _) row34_2083 (by decide +kernel)

private theorem row34_2085 : Good 34 5 11 548199348762 5848849267910 :=
  .step 965436 (.zero _ _) row34_2084 (by decide +kernel)

private theorem row34_2086 : Good 34 5 12 546561589482 6377065121984 :=
  .step 968099 row34_2074 row34_2085 (by decide +kernel)

private theorem row34_2087 : Good 34 5 13 543687431946 6885807180788 :=
  .step 970540 row34_2073 row34_2086 (by decide +kernel)

private theorem row34_2088 : Good 34 5 14 539711449012 7373393303688 :=
  .step 972836 row34_2071 row34_2087 (by decide +kernel)

private theorem row34_2089 : Good 34 5 15 534745031417 7838297733419 :=
  .step 974966 row34_2070 row34_2088 (by decide +kernel)

private theorem row34_2090 : Good 34 5 16 528892532833 8279298273302 :=
  .step 976917 row34_2069 row34_2089 (by decide +kernel)

private theorem row34_2091 : Good 34 5 17 522261386477 8695617493210 :=
  .step 978781 row34_2068 row34_2090 (by decide +kernel)

private theorem row34_2092 : Good 34 5 18 516908646615 9121733885605 :=
  .step 980503 row34_2067 row34_2091 (by decide +kernel)

private theorem row34_2093 : Good 34 4 17 398809432976 6619715754862 :=
  .step 978444 (.zero _ _) row34_2069 (by decide +kernel)

private theorem row34_2094 : Good 34 5 17 522254350617 8695498641248 :=
  .step 978747 row34_2093 row34_2090 (by decide +kernel)

private theorem row34_2095 : Good 34 4 15 442555753297 6468685021410 :=
  .step 974505 (.zero _ _) row34_2042 (by decide +kernel)

private theorem row34_2096 : Good 34 4 16 419923166145 6553763987152 :=
  .step 976522 (.zero _ _) row34_2095 (by decide +kernel)

private theorem row34_2097 : Good 34 4 13 491138817434 6207814961511 :=
  .step 969960 (.zero _ _) row34_2046 (by decide +kernel)

private theorem row34_2098 : Good 34 4 14 465918171299 6349265275102 :=
  .step 972299 (.zero _ _) row34_2097 (by decide +kernel)

private theorem row34_2099 : Good 34 4 15 442042235064 6461143169886 :=
  .step 974428 (.zero _ _) row34_2098 (by decide +kernel)

private theorem row34_2100 : Good 34 4 14 465488755725 6343395494526 :=
  .step 972258 (.zero _ _) row34_2073 (by decide +kernel)

private theorem row34_2101 : Good 34 4 13 489854081322 6191539430589 :=
  .step 969869 (.zero _ _) row34_2074 (by decide +kernel)

private theorem row34_2102 : Good 34 5 1 942728924373 896006847148 :=
  .step 866359 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_2103 : Good 34 5 2 891041186783 1699493829750 :=
  .step 907312 (.zero _ _) row34_2102 (by decide +kernel)

private theorem row34_2104 : Good 34 5 3 842974462098 2418343500444 :=
  .step 923031 (.zero _ _) row34_2103 (by decide +kernel)

private theorem row34_2105 : Good 34 5 4 797962159852 3059541438500 :=
  .step 933034 (.zero _ _) row34_2104 (by decide +kernel)

private theorem row34_2106 : Good 34 5 5 755669863835 3629425484022 :=
  .step 940410 (.zero _ _) row34_2105 (by decide +kernel)

private theorem row34_2107 : Good 34 5 6 715857897196 4133823690928 :=
  .step 946367 (.zero _ _) row34_2106 (by decide +kernel)

private theorem row34_2108 : Good 34 5 7 678325462174 4578051602179 :=
  .step 951213 (.zero _ _) row34_2107 (by decide +kernel)

private theorem row34_2109 : Good 34 5 8 642909805252 4967054318259 :=
  .step 955435 (.zero _ _) row34_2108 (by decide +kernel)

private theorem row34_2110 : Good 34 5 9 609465437761 5305379963269 :=
  .step 959119 (.zero _ _) row34_2109 (by decide +kernel)

private theorem row34_2111 : Good 34 5 10 577863027557 5597235039584 :=
  .step 962390 (.zero _ _) row34_2110 (by decide +kernel)

private theorem row34_2112 : Good 34 5 11 547985825720 5846511293171 :=
  .step 965330 (.zero _ _) row34_2111 (by decide +kernel)

private theorem row34_2113 : Good 34 5 12 519727536120 6056811984013 :=
  .step 968002 (.zero _ _) row34_2112 (by decide +kernel)

private theorem row34_2114 : Good 34 5 13 518190790237 6556356974316 :=
  .step 970496 row34_2101 row34_2113 (by decide +kernel)

private theorem row34_2115 : Good 34 5 14 515485669990 7036424932775 :=
  .step 972754 row34_2100 row34_2114 (by decide +kernel)

private theorem row34_2116 : Good 34 5 15 511723616965 7495301591382 :=
  .step 974851 row34_2099 row34_2115 (by decide +kernel)

private theorem row34_2117 : Good 34 5 16 507030355579 7931913894537 :=
  .step 976845 row34_2096 row34_2116 (by decide +kernel)

private theorem row34_2118 : Good 34 4 15 441633919027 6455157897091 :=
  .step 974389 (.zero _ _) row34_2100 (by decide +kernel)

private theorem row34_2119 : Good 34 4 14 464697370916 6332593738950 :=
  .step 972216 (.zero _ _) row34_2101 (by decide +kernel)

private theorem row34_2120 : Good 34 5 1 942608206773 895862671091 :=
  .step 864426 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_2121 : Good 34 5 2 890905004988 1699200596962 :=
  .step 906902 (.zero _ _) row34_2120 (by decide +kernel)

private theorem row34_2122 : Good 34 5 3 842834195935 2417906409554 :=
  .step 922799 (.zero _ _) row34_2121 (by decide +kernel)

private theorem row34_2123 : Good 34 5 4 797821985456 3058969181935 :=
  .step 932872 (.zero _ _) row34_2122 (by decide +kernel)

private theorem row34_2124 : Good 34 5 5 755531795420 3628727995524 :=
  .step 940285 (.zero _ _) row34_2123 (by decide +kernel)

private theorem row34_2125 : Good 34 5 6 715723078114 4133011501536 :=
  .step 946266 (.zero _ _) row34_2124 (by decide +kernel)

private theorem row34_2126 : Good 34 5 7 678194496560 4577134957167 :=
  .step 951127 (.zero _ _) row34_2125 (by decide +kernel)

private theorem row34_2127 : Good 34 5 8 642783042800 4966043201734 :=
  .step 955360 (.zero _ _) row34_2126 (by decide +kernel)

private theorem row34_2128 : Good 34 5 9 609343121180 5304284491694 :=
  .step 959054 (.zero _ _) row34_2127 (by decide +kernel)

private theorem row34_2129 : Good 34 5 10 577745216731 5596064281748 :=
  .step 962331 (.zero _ _) row34_2128 (by decide +kernel)

private theorem row34_2130 : Good 34 5 11 547872550742 5845274217424 :=
  .step 965277 (.zero _ _) row34_2129 (by decide +kernel)

private theorem row34_2131 : Good 34 5 12 519618773692 6055517053730 :=
  .step 967954 (.zero _ _) row34_2130 (by decide +kernel)

private theorem row34_2132 : Good 34 5 13 492887471310 6230143587394 :=
  .step 970452 (.zero _ _) row34_2131 (by decide +kernel)

private theorem row34_2133 : Good 34 5 14 491440455814 6702671160866 :=
  .step 972713 row34_2119 row34_2132 (by decide +kernel)

private theorem row34_2134 : Good 34 5 15 488889080560 7155758299518 :=
  .step 974813 row34_2118 row34_2133 (by decide +kernel)

private theorem row34_2135 : Good 34 5 1 942334485701 895543478440 :=
  .step 860073 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_2136 : Good 34 5 2 890601063015 1698554749262 :=
  .step 906063 (.zero _ _) row34_2135 (by decide +kernel)

private theorem row34_2137 : Good 34 5 3 842523488217 2416947034314 :=
  .step 922329 (.zero _ _) row34_2136 (by decide +kernel)

private theorem row34_2138 : Good 34 5 4 797512890682 3057716127920 :=
  .step 932544 (.zero _ _) row34_2137 (by decide +kernel)

private theorem row34_2139 : Good 34 5 5 755228353127 3627203743234 :=
  .step 940033 (.zero _ _) row34_2138 (by decide +kernel)

private theorem row34_2140 : Good 34 5 6 715427455905 4131239048746 :=
  .step 946061 (.zero _ _) row34_2139 (by decide +kernel)

private theorem row34_2141 : Good 34 5 7 677907908577 4575137304967 :=
  .step 950954 (.zero _ _) row34_2140 (by decide +kernel)

private theorem row34_2142 : Good 34 5 8 642506185773 4963842807315 :=
  .step 955211 (.zero _ _) row34_2141 (by decide +kernel)

private theorem row34_2143 : Good 34 5 9 609076338541 5301902845336 :=
  .step 958923 (.zero _ _) row34_2142 (by decide +kernel)

private theorem row34_2144 : Good 34 5 10 577488627009 5593521779003 :=
  .step 962214 (.zero _ _) row34_2143 (by decide +kernel)

private theorem row34_2145 : Good 34 5 11 547626118412 5842590031994 :=
  .step 965171 (.zero _ _) row34_2144 (by decide +kernel)

private theorem row34_2146 : Good 34 5 12 519382365488 6052709186513 :=
  .step 967857 (.zero _ _) row34_2145 (by decide +kernel)

private theorem row34_2147 : Good 34 5 13 492660900354 6227228994241 :=
  .step 970363 (.zero _ _) row34_2146 (by decide +kernel)

private theorem row34_2148 : Good 34 5 14 467370285438 6369221620369 :=
  .step 972631 (.zero _ _) row34_2147 (by decide +kernel)

private theorem row34_2149 : Good 34 5 1 942177179530 895364348668 :=
  .step 857590 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_2150 : Good 34 5 2 890429236479 1698194382378 :=
  .step 905634 (.zero _ _) row34_2149 (by decide +kernel)

private theorem row34_2151 : Good 34 5 3 842349200508 2416413727423 :=
  .step 922091 (.zero _ _) row34_2150 (by decide +kernel)

private theorem row34_2152 : Good 34 5 4 797340375836 3057021573159 :=
  .step 932379 (.zero _ _) row34_2151 (by decide +kernel)

private theorem row34_2153 : Good 34 5 5 755059575764 3626360658466 :=
  .step 939906 (.zero _ _) row34_2152 (by decide +kernel)

private theorem row34_2154 : Good 34 5 6 715263468825 4130260435025 :=
  .step 945958 (.zero _ _) row34_2153 (by decide +kernel)

private theorem row34_2155 : Good 34 5 7 677749306868 4574036231815 :=
  .step 950868 (.zero _ _) row34_2154 (by decide +kernel)

private theorem row34_2156 : Good 34 5 8 642353267642 4962631753053 :=
  .step 955137 (.zero _ _) row34_2155 (by decide +kernel)

private theorem row34_2157 : Good 34 5 9 608929196009 5300593409212 :=
  .step 958857 (.zero _ _) row34_2156 (by decide +kernel)

private theorem row34_2158 : Good 34 5 10 577347279458 5592125182271 :=
  .step 962155 (.zero _ _) row34_2157 (by decide +kernel)

private theorem row34_2159 : Good 34 5 11 547490525353 5841116962413 :=
  .step 965118 (.zero _ _) row34_2158 (by decide +kernel)

private theorem row34_2160 : Good 34 5 12 519252437410 6051169683486 :=
  .step 967809 (.zero _ _) row34_2159 (by decide +kernel)

private theorem row34_2161 : Good 34 5 13 492536481691 6225632009264 :=
  .step 970318 (.zero _ _) row34_2160 (by decide +kernel)

private theorem row34_2162 : Good 34 5 1 942002272930 895168418935 :=
  .step 854845 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_2163 : Good 34 5 2 890240439380 1697801948644 :=
  .step 905199 (.zero _ _) row34_2162 (by decide +kernel)

private theorem row34_2164 : Good 34 5 3 842158758927 2415834564178 :=
  .step 921851 (.zero _ _) row34_2163 (by decide +kernel)

private theorem row34_2165 : Good 34 5 4 797152479600 3056268629165 :=
  .step 932212 (.zero _ _) row34_2164 (by decide +kernel)

private theorem row34_2166 : Good 34 5 5 754876191106 3625448066152 :=
  .step 939778 (.zero _ _) row34_2165 (by decide +kernel)

private theorem row34_2167 : Good 34 5 6 715085645408 4129202615411 :=
  .step 945855 (.zero _ _) row34_2166 (by decide +kernel)

private theorem row34_2168 : Good 34 5 7 677577558116 4572847141224 :=
  .step 950781 (.zero _ _) row34_2167 (by decide +kernel)

private theorem row34_2169 : Good 34 5 8 642187854849 4961324885332 :=
  .step 955062 (.zero _ _) row34_2168 (by decide +kernel)

private theorem row34_2170 : Good 34 5 9 608770209756 5299181597510 :=
  .step 958791 (.zero _ _) row34_2169 (by decide +kernel)

private theorem row34_2171 : Good 34 5 10 577194703166 5590620544675 :=
  .step 962096 (.zero _ _) row34_2170 (by decide +kernel)

private theorem row34_2172 : Good 34 5 11 547344284862 5839531008920 :=
  .step 965065 (.zero _ _) row34_2171 (by decide +kernel)

private theorem row34_2173 : Good 34 5 12 519112383958 6049512879948 :=
  .step 967760 (.zero _ _) row34_2172 (by decide +kernel)

private theorem row34_2174 : Good 34 5 1 941580353098 894707782051 :=
  .step 848291 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_2175 : Good 34 5 2 889793367649 1696885447492 :=
  .step 904305 (.zero _ _) row34_2174 (by decide +kernel)

private theorem row34_2176 : Good 34 5 3 841711853926 2414488285736 :=
  .step 921365 (.zero _ _) row34_2175 (by decide +kernel)

private theorem row34_2177 : Good 34 5 4 796714151683 3054524767600 :=
  .step 931877 (.zero _ _) row34_2176 (by decide +kernel)

private theorem row34_2178 : Good 34 5 5 754450207206 3623340491936 :=
  .step 939522 (.zero _ _) row34_2177 (by decide +kernel)

private theorem row34_2179 : Good 34 5 6 714673869514 4126764986604 :=
  .step 945648 (.zero _ _) row34_2178 (by decide +kernel)

private theorem row34_2180 : Good 34 5 7 677180841965 4570111990345 :=
  .step 950606 (.zero _ _) row34_2179 (by decide +kernel)

private theorem row34_2181 : Good 34 5 8 641806558346 4958323454434 :=
  .step 954911 (.zero _ _) row34_2180 (by decide +kernel)

private theorem row34_2182 : Good 34 5 9 608404395557 5295943760807 :=
  .step 958659 (.zero _ _) row34_2181 (by decide +kernel)

private theorem row34_2183 : Good 34 5 10 576844192853 5587174167802 :=
  .step 961978 (.zero _ _) row34_2182 (by decide +kernel)

private theorem row34_2184 : Good 34 5 11 547008764793 5835902122193 :=
  .step 964958 (.zero _ _) row34_2183 (by decide +kernel)

private theorem row34_2185 : Good 34 5 1 941003103000 894099109841 :=
  .step 839476 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_2186 : Good 34 5 2 889197898350 1695687141045 :=
  .step 903382 (.zero _ _) row34_2185 (by decide +kernel)

private theorem row34_2187 : Good 34 5 3 841124130008 2412740038168 :=
  .step 920870 (.zero _ _) row34_2186 (by decide +kernel)

private theorem row34_2188 : Good 34 5 4 796142358573 3052271638012 :=
  .step 931538 (.zero _ _) row34_2187 (by decide +kernel)

private theorem row34_2189 : Good 34 5 5 753897718580 3620628057432 :=
  .step 939263 (.zero _ _) row34_2188 (by decide +kernel)

private theorem row34_2190 : Good 34 5 6 714142186125 4123637828680 :=
  .step 945439 (.zero _ _) row34_2189 (by decide +kernel)

private theorem row34_2191 : Good 34 5 7 676670477869 4566612813372 :=
  .step 950430 (.zero _ _) row34_2190 (by decide +kernel)

private theorem row34_2192 : Good 34 5 8 641317556103 4954492937821 :=
  .step 954760 (.zero _ _) row34_2191 (by decide +kernel)

private theorem row34_2193 : Good 34 5 9 607936452813 5291819942398 :=
  .step 958526 (.zero _ _) row34_2192 (by decide +kernel)

private theorem row34_2194 : Good 34 5 10 576396824870 5582792644372 :=
  .step 961859 (.zero _ _) row34_2193 (by decide +kernel)

private theorem row34_2195 : Good 34 5 1 940089852041 893170541203 :=
  .step 825877 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_2196 : Good 34 5 2 888283172999 1693881128110 :=
  .step 902427 (.zero _ _) row34_2195 (by decide +kernel)

private theorem row34_2197 : Good 34 5 3 840234031963 2410126370197 :=
  .step 920367 (.zero _ _) row34_2196 (by decide +kernel)

private theorem row34_2198 : Good 34 5 4 795284149856 3048922833493 :=
  .step 931194 (.zero _ _) row34_2197 (by decide +kernel)

private theorem row34_2199 : Good 34 5 5 753073898390 3616615215456 :=
  .step 939001 (.zero _ _) row34_2198 (by decide +kernel)

private theorem row34_2200 : Good 34 5 6 713353451292 4119029237690 :=
  .step 945229 (.zero _ _) row34_2199 (by decide +kernel)

private theorem row34_2201 : Good 34 5 7 675916522579 4561472671358 :=
  .step 950253 (.zero _ _) row34_2200 (by decide +kernel)

private theorem row34_2202 : Good 34 5 8 640597662435 4948881665310 :=
  .step 954608 (.zero _ _) row34_2201 (by decide +kernel)

private theorem row34_2203 : Good 34 5 9 607249610870 5285793707654 :=
  .step 958392 (.zero _ _) row34_2202 (by decide +kernel)

private theorem row34_2204 : Good 34 5 1 937809901036 890942272693 :=
  .step 793670 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_2205 : Good 34 5 2 886075238630 1689609774692 :=
  .step 901437 (.zero _ _) row34_2204 (by decide +kernel)

private theorem row34_2206 : Good 34 5 3 838120245892 2404004245085 :=
  .step 919854 (.zero _ _) row34_2205 (by decide +kernel)

private theorem row34_2207 : Good 34 5 4 793267579361 3041135224067 :=
  .step 930846 (.zero _ _) row34_2206 (by decide +kernel)

private theorem row34_2208 : Good 34 5 5 751153189212 3607336973846 :=
  .step 938738 (.zero _ _) row34_2207 (by decide +kernel)

private theorem row34_2209 : Good 34 5 6 711521379156 4108398743446 :=
  .step 944910 (.zero _ _) row34_2208 (by decide +kernel)

private theorem row34_2210 : Good 34 5 7 674174006476 4549663784310 :=
  .step 950076 (.zero _ _) row34_2209 (by decide +kernel)

private theorem row34_2211 : Good 34 5 8 638940846598 4936034978070 :=
  .step 954455 (.zero _ _) row34_2210 (by decide +kernel)

private theorem row34_2212 : Good 34 6 1 943526869012 897028112194 :=
  .step 879344 (.zero _ _) (.last _) (by decide +kernel)

private theorem row34_2213 : Good 34 6 2 891979994979 1701597081345 :=
  .step 910750 (.zero _ _) row34_2212 (by decide +kernel)

private theorem row34_2214 : Good 34 6 3 843961354985 2421505613158 :=
  .step 925037 (.zero _ _) row34_2213 (by decide +kernel)

private theorem row34_2215 : Good 34 6 4 798961276338 3063708731395 :=
  .step 934456 (.zero _ _) row34_2214 (by decide +kernel)

private theorem row34_2216 : Good 34 6 5 756663008679 3634530903322 :=
  .step 941513 (.zero _ _) row34_2215 (by decide +kernel)

private theorem row34_2217 : Good 34 6 6 716834560529 4139794594249 :=
  .step 947266 (.zero _ _) row34_2216 (by decide +kernel)

private theorem row34_2218 : Good 34 6 7 679282528980 4584836208685 :=
  .step 952058 (.zero _ _) row34_2217 (by decide +kernel)

private theorem row34_2219 : Good 34 6 8 677177648836 5246149394891 :=
  .step 956094 row34_2211 row34_2218 (by decide +kernel)

private theorem row34_2220 : Good 34 6 9 673542061947 5888849513035 :=
  .step 959701 row34_2203 row34_2219 (by decide +kernel)

private theorem row34_2221 : Good 34 6 10 668507401308 6509951846040 :=
  .step 962910 row34_2194 row34_2220 (by decide +kernel)

private theorem row34_2222 : Good 34 6 11 662228793647 7107197181540 :=
  .step 965853 row34_2184 row34_2221 (by decide +kernel)

private theorem row34_2223 : Good 34 6 12 654852084998 7678781124683 :=
  .step 968480 row34_2173 row34_2222 (by decide +kernel)

private theorem row34_2224 : Good 34 6 13 646505500057 8223208209453 :=
  .step 970892 row34_2161 row34_2223 (by decide +kernel)

private theorem row34_2225 : Good 34 6 14 637314034801 8739414863435 :=
  .step 973121 row34_2148 row34_2224 (by decide +kernel)

private theorem row34_2226 : Good 34 6 15 629713952983 9261537781644 :=
  .step 975231 row34_2134 row34_2225 (by decide +kernel)

private theorem row34_2227 : Good 34 6 16 623443752076 9790044051704 :=
  .step 977165 row34_2117 row34_2226 (by decide +kernel)

private theorem row34_2228 : Good 34 6 17 618281360960 10325068573333 :=
  .step 979014 row34_2094 row34_2227 (by decide +kernel)

private theorem row34_2229 : Good 34 6 18 613118330854 10849897551449 :=
  .step 980755 row34_2092 row34_2228 (by decide +kernel)

private theorem row34_2230 : Good 34 6 19 609100039833 11386298570559 :=
  .step 982370 row34_2065 row34_2229 (by decide +kernel)

private theorem row34_2231 : Good 34 6 20 605168440938 11916488387316 :=
  .step 983930 row34_2037 row34_2230 (by decide +kernel)

private theorem row34_2232 : Good 34 6 21 602391420005 12463151766117 :=
  .step 985412 row34_1994 row34_2231 (by decide +kernel)

private theorem row34_2233 : Good 34 6 22 599631789423 13004693570822 :=
  .step 986799 row34_1995 row34_2232 (by decide +kernel)

private theorem row34_2234 : Good 34 6 23 596996290699 13543616133836 :=
  .step 988149 row34_1989 row34_2233 (by decide +kernel)

private theorem row34_2235 : Good 34 6 24 595584043025 14106663199618 :=
  .step 989441 row34_1918 row34_2234 (by decide +kernel)

private theorem row34_2236 : Good 34 6 25 594171925596 14666906092019 :=
  .step 990680 row34_1919 row34_2235 (by decide +kernel)

private theorem row34_2237 : Good 34 6 26 593055622774 15232030980367 :=
  .step 991869 row34_1868 row34_2236 (by decide +kernel)

private theorem row34_2238 : Good 34 6 27 591975095058 15795899763754 :=
  .step 993014 row34_1869 row34_2237 (by decide +kernel)

private theorem row34_2239 : Good 34 6 28 590926897859 16358521563388 :=
  .step 994116 row34_1870 row34_2238 (by decide +kernel)

private theorem row34_2240 : Good 34 6 29 590898747099 16948634787236 :=
  .step 995180 row34_1726 row34_2239 (by decide +kernel)

private theorem row34_2241 : Good 34 6 30 590856559246 17538272368605 :=
  .step 996207 row34_1727 row34_2240 (by decide +kernel)

private theorem row34_2242 : Good 34 6 31 590797185415 18127295248126 :=
  .step 997201 row34_1728 row34_2241 (by decide +kernel)

private theorem row34_2243 : Good 34 6 32 590717266225 18715545102579 :=
  .step 998163 row34_1729 row34_2242 (by decide +kernel)

theorem certificate34 : Good 34 6 33 590613256901 19302844093332 :=
  .step 999095 row34_1730 row34_2243 (by decide +kernel)

end Prophet58.Polar.Grid
