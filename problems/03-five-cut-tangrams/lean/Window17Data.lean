import Upper

namespace Tangrams.ConcreteWindow17

def rowValue (a : Fin 17) : Nat :=
  if a.val = 0 then 5363900571470581828846358127648683291690397591135749003374343788426808692904141154273908433651212494747040630356600928237881553229049752590539431636054529324698181329418299252589 else
  if a.val = 1 then 5363967338793564065006991484119707187999822592382974386932121937429976097647659856184630710905621627849875361019985957701998566243359730352744214214540347798674948941927647104191 else
  if a.val = 2 then 5363945672814127992073410806189020331882426736641263038613948728076833643525077485716192715310131904639912198883211842144448086420765651744691682932044632746029921702071077104792 else
  if a.val = 3 then 5363791255451552061022767133168418046453282561217471063505170783702068604026317221737713381475188602106290754974791866738784577622767815052412941787836961551409048617598445737322 else
  if a.val = 4 then 5363790894718150576743205871396681286813388632176439001943005554804936531791256405686751870038122758421989330640424067668202510398141863241873593343467088869346801225033917373722 else
  if a.val = 5 then 5363952726579859749327989552010252091748717013584287897314245617470751943030463437370489258977201832832026786485257822291077937130371292778947795438246587480102608500179496245107 else
  if a.val = 6 then 5363781693591240112187283497206810187662160431224999184435853120781757413723687144266303801831185543810178510673271055639868208151370625951477049266249360724637113395281600271671 else
  if a.val = 7 then 5363793987725501935651700367783565415324438199044220858056204856002867627156192303676698693626904021400448294199300304985488004887175157362390349924731791390592927127567524956647 else
  if a.val = 8 then 5363951722981590704900041554496362269131649248274710496750950869978772881090125875966393109247202616424633803322782132616708562102962395235371360041162064977148109358379164478822 else
  if a.val = 9 then 5363967218002560520842109130504998485448111690056266399378557831255823846666904523667972675541765066442365154277147498199760306888364902189313797568532340448465365466223916566166 else
  if a.val = 10 then 5363950489464624373232807564001344552734554983508496537363065134072965949365132188408621448285618630681763873492451827541976630947968961782685484874528946438370014125529240378522 else
  if a.val = 11 then 5363780379238400243342562025841247780522519496382020178035669092398004735575010755740782678738440950018405069927785654405423940691994608395114090941618840050945511299636030006847 else
  if a.val = 12 then 5363951763718175756476960313780583441218882153610172194373664366566733121713418421572229134797490309373579030573874547073048861803975646089947069288351200717885364785852621301947 else
  if a.val = 13 then 5363957220751599299789311387048651056565087787580461065643793515988667080069974741371323956408259060468910500458256395745721646716762297141044210158114388687737773377748609837296 else
  if a.val = 14 then 5363950373076725102622373547073161634149825783905849141792815820811823262854096266467192209346135816597024905840433564250785044000657232306886668269870156927380906689975983167071 else
  if a.val = 15 then 5363804168886000803973089714524157258833621082712673719275005664364453113663392208303981064738928243124723288109007200602265254253742416676068617595243592649053316224561605294242 else
  5363968382458581183271247479012204154577484266655356973390405346041221458379812179942311563375380438482697788975419120525072064524641718148133692800817582952844758292475727844867

def code (a : Fin 17) (i : Nat) : Nat :=
  rowValue a / 5 ^ (255 - i) % 5

def next (phase : Nat) : Bool := decide (250 ≤ phase)

def key (a b : Fin 17) (phase : Nat) : Nat :=
  (List.range 19).foldl (fun total j =>
    5 * total + Upper.ReadWindow code a b phase j) 0

def label (a b : Fin 17) (phase : Nat) : Nat :=
  17 * phase + (Upper.Decode next phase a b).val

private def bucket0 (key : Nat) : Nat :=
  if key < 1203069602932 then
    if key < 1078334616834 then
      if key < 888783480863 then
        if key < 852550087085 then
          if key < 843587678420 then
            if key < 829807689235 then
              if key < 829012860363 then
                if key < 826339563470 then
                  3838
                else
                  4136
              else
                if key < 829273716959 then
                  1574
                else
                  2721
            else
              if key < 842826516847 then
                if key < 835731117596 then
                  1098
                else
                  1732
              else
                if key < 843073883654 then
                  3049
                else
                  1636
          else
            if key < 850285494930 then
              if key < 849196147991 then
                if key < 847627416642 then
                  2260
                else
                  2091
              else
                if key < 849553940830 then
                  3759
                else
                  226
            else
              if key < 850384645513 then
                if key < 850363409720 then
                  1935
                else
                  319
              else
                if key < 852133433027 then
                  2617
                else
                  2086
        else
          if key < 872516186451 then
            if key < 865828779853 then
              if key < 861295731452 then
                if key < 861282115347 then
                  934
                else
                  752
              else
                if key < 864127091580 then
                  1053
                else
                  732
            else
              if key < 869059442097 then
                if key < 868149636191 then
                  3993
                else
                  3696
              else
                if key < 872122142078 then
                  406
                else
                  2733
          else
            if key < 882346752103 then
              if key < 879481674434 then
                if key < 879405809558 then
                  863
                else
                  807
              else
                if key < 881117821430 then
                  2265
                else
                  926
            else
              if key < 887732681515 then
                if key < 882650093058 then
                  2741
                else
                  995
              else
                if key < 887884887098 then
                  501
                else
                  3180
      else
        if key < 895034694917 then
          if key < 895034694455 then
            if key < 895034694417 then
              if key < 888934192596 then
                if key < 888890301664 then
                  2943
                else
                  952
              else
                if key < 891915674448 then
                  619
                else
                  407
            else
              if key < 895034694447 then
                if key < 895034694421 then
                  4242
                else
                  4242
              else
                if key < 895034694448 then
                  4242
                else
                  4242
          else
            if key < 895034694897 then
              if key < 895034694757 then
                if key < 895034694484 then
                  4242
                else
                  4242
              else
                if key < 895034694884 then
                  4242
                else
                  4242
            else
              if key < 895034694901 then
                if key < 895034694898 then
                  4242
                else
                  4242
              else
                if key < 895034694904 then
                  4242
                else
                  4242
        else
          if key < 904764282691 then
            if key < 901394293383 then
              if key < 895034694948 then
                if key < 895034694945 then
                  4242
                else
                  4242
              else
                if key < 899094885089 then
                  4242
                else
                  1563
            else
              if key < 902328851016 then
                if key < 902308899013 then
                  541
                else
                  887
              else
                if key < 902559209184 then
                  3261
                else
                  2778
          else
            if key < 906827282464 then
              if key < 905540570904 then
                if key < 905308449514 then
                  2511
                else
                  2244
              else
                if key < 905594205352 then
                  3233
                else
                  2076
            else
              if key < 1075275511933 then
                if key < 1075275511930 then
                  3122
                else
                  4191
              else
                if key < 1075275511934 then
                  4191
                else
                  4191
    else
      if key < 1184622742679 then
        if key < 1122222095527 then
          if key < 1100640395477 then
            if key < 1092807395896 then
              if key < 1084185303484 then
                if key < 1079618451359 then
                  3205
                else
                  2819
              else
                if key < 1084274290179 then
                  547
                else
                  3093
            else
              if key < 1095376722323 then
                if key < 1093863744095 then
                  321
                else
                  153
              else
                if key < 1100529573073 then
                  659
                else
                  1300
          else
            if key < 1118351772017 then
              if key < 1100965946547 then
                if key < 1100841138951 then
                  4156
                else
                  613
              else
                if key < 1117641039411 then
                  888
                else
                  1045
            else
              if key < 1118369995551 then
                if key < 1118369769080 then
                  2495
                else
                  2056
              else
                if key < 1122089001011 then
                  4066
                else
                  3298
        else
          if key < 1171303166847 then
            if key < 1161428816066 then
              if key < 1124342427146 then
                if key < 1124098520585 then
                  3858
                else
                  1484
              else
                if key < 1124946997416 then
                  308
                else
                  1809
            else
              if key < 1168284887232 then
                if key < 1163275830660 then
                  1232
                else
                  3936
              else
                if key < 1169515966022 then
                  1707
                else
                  410
          else
            if key < 1174147291823 then
              if key < 1173018021429 then
                if key < 1172442748570 then
                  2679
                else
                  2869
              else
                if key < 1173201321383 then
                  3840
                else
                  3496
            else
              if key < 1177338028422 then
                if key < 1176930243183 then
                  3266
                else
                  3871
              else
                if key < 1184622452396 then
                  2565
                else
                  11
      else
        if key < 1185475358232 then
          if key < 1184660022240 then
            if key < 1184627706480 then
              if key < 1184624854472 then
                if key < 1184624774802 then
                  6
                else
                  4
              else
                if key < 1184625457911 then
                  3
                else
                  7
            else
              if key < 1184658958455 then
                if key < 1184648997558 then
                  15
                else
                  0
              else
                if key < 1184659996535 then
                  2
                else
                  14
          else
            if key < 1184661508885 then
              if key < 1184660303667 then
                if key < 1184660294670 then
                  10
                else
                  8
              else
                if key < 1184660516320 then
                  12
                else
                  5
            else
              if key < 1184663743514 then
                if key < 1184663716836 then
                  13
                else
                  9
              else
                if key < 1184663974013 then
                  1
                else
                  16
        else
          if key < 1196766185680 then
            if key < 1193028142359 then
              if key < 1186658649763 then
                if key < 1186260454584 then
                  1368
                else
                  3350
              else
                if key < 1188306751177 then
                  3051
                else
                  2649
            else
              if key < 1194220256580 then
                if key < 1194070728367 then
                  1904
                else
                  1612
              else
                if key < 1194368036315 then
                  1440
                else
                  1590
          else
            if key < 1200602396192 then
              if key < 1199124769008 then
                if key < 1198891087086 then
                  852
                else
                  1247
              else
                if key < 1200325459178 then
                  3634
                else
                  383
            else
              if key < 1202020830861 then
                if key < 1200980165240 then
                  2172
                else
                  3099
              else
                if key < 1202801869184 then
                  2931
                else
                  3948
  else
    if key < 1305283814641 then
      if key < 1254739360851 then
        if key < 1242204958389 then
          if key < 1213885978542 then
            if key < 1210578246308 then
              if key < 1206570131528 then
                if key < 1206252818153 then
                  743
                else
                  477
              else
                if key < 1210578246305 then
                  1795
                else
                  4183
            else
              if key < 1211067247148 then
                if key < 1210578246309 then
                  4183
                else
                  4183
              else
                if key < 1211714209704 then
                  1688
                else
                  2288
          else
            if key < 1236665580255 then
              if key < 1232521707980 then
                if key < 1227451826427 then
                  1316
                else
                  2209
              else
                if key < 1235177916355 then
                  1799
                else
                  3519
            else
              if key < 1238238979007 then
                if key < 1238026080547 then
                  1291
                else
                  2250
              else
                if key < 1241740498197 then
                  2293
                else
                  3404
        else
          if key < 1254437705763 then
            if key < 1247454458316 then
              if key < 1244301422857 then
                if key < 1242596902755 then
                  1599
                else
                  723
              else
                if key < 1245522987228 then
                  1026
                else
                  3768
            else
              if key < 1253432357211 then
                if key < 1253401315476 then
                  3906
                else
                  669
              else
                if key < 1253751025704 then
                  1365
                else
                  1992
          else
            if key < 1254739360764 then
              if key < 1254739360758 then
                if key < 1254593862166 then
                  2119
                else
                  489
              else
                if key < 1254739360759 then
                  4224
                else
                  4224
            else
              if key < 1254739360771 then
                if key < 1254739360766 then
                  4224
                else
                  4224
              else
                if key < 1254739360826 then
                  4224
                else
                  4224
      else
        if key < 1278422588777 then
          if key < 1268124150920 then
            if key < 1254739360864 then
              if key < 1254739360855 then
                if key < 1254739360854 then
                  4224
                else
                  4224
              else
                if key < 1254739360858 then
                  4224
                else
                  4224
            else
              if key < 1265585029463 then
                if key < 1254770093042 then
                  4224
                else
                  464
              else
                if key < 1267378778788 then
                  813
                else
                  4110
          else
            if key < 1276992642634 then
              if key < 1268574879413 then
                if key < 1268171658173 then
                  3853
                else
                  724
              else
                if key < 1276153102982 then
                  3616
                else
                  1083
            else
              if key < 1277422807413 then
                if key < 1277088805515 then
                  466
                else
                  1097
              else
                if key < 1277576996586 then
                  3256
                else
                  3225
        else
          if key < 1291434026179 then
            if key < 1279949591179 then
              if key < 1279034561222 then
                if key < 1278863900545 then
                  2362
                else
                  1305
              else
                if key < 1279217361360 then
                  4033
                else
                  3453
            else
              if key < 1290358526660 then
                if key < 1287066760053 then
                  2177
                else
                  512
              else
                if key < 1290497017770 then
                  3769
                else
                  2927
          else
            if key < 1293527468051 then
              if key < 1291959330711 then
                if key < 1291666362295 then
                  2188
                else
                  1330
              else
                if key < 1292569014153 then
                  3607
                else
                  1152
            else
              if key < 1302034330288 then
                if key < 1293660803545 then
                  1146
                else
                  147
              else
                if key < 1305193799632 then
                  1428
                else
                  4090
    else
      if key < 1363601208898 then
        if key < 1359214622828 then
          if key < 1346090399472 then
            if key < 1309409927698 then
              if key < 1308209917391 then
                if key < 1305792102639 then
                  1437
                else
                  623
              else
                if key < 1309402205197 then
                  1481
                else
                  3883
            else
              if key < 1345624081073 then
                if key < 1344194053319 then
                  3767
                else
                  3112
              else
                if key < 1345675647923 then
                  3503
                else
                  2735
          else
            if key < 1352107308948 then
              if key < 1349724906970 then
                if key < 1346283444242 then
                  3240
                else
                  1533
              else
                if key < 1351761451207 then
                  2044
                else
                  178
            else
              if key < 1356863442426 then
                if key < 1355262916779 then
                  902
                else
                  910
              else
                if key < 1356910876202 then
                  3744
                else
                  346
        else
          if key < 1363601206654 then
            if key < 1363601206461 then
              if key < 1362882719926 then
                if key < 1362234106455 then
                  1621
                else
                  1881
              else
                if key < 1362950536347 then
                  737
                else
                  3763
            else
              if key < 1363601206610 then
                if key < 1363601206480 then
                  4261
                else
                  4256
              else
                if key < 1363601206615 then
                  4254
                else
                  4253
          else
            if key < 1363601208864 then
              if key < 1363601208160 then
                if key < 1363601206798 then
                  4257
                else
                  4265
              else
                if key < 1363601208798 then
                  4250
                else
                  4252
            else
              if key < 1363601208883 then
                if key < 1363601208866 then
                  4264
                else
                  4260
              else
                if key < 1363601208884 then
                  4258
                else
                  4262
      else
        if key < 1397355230771 then
          if key < 1383184340267 then
            if key < 1363936689703 then
              if key < 1363601209102 then
                if key < 1363601208961 then
                  4255
                else
                  4263
              else
                if key < 1363601209104 then
                  4259
                else
                  4251
            else
              if key < 1380204032357 then
                if key < 1380108083089 then
                  1718
                else
                  2035
              else
                if key < 1382283803789 then
                  681
                else
                  1433
          else
            if key < 1390530522605 then
              if key < 1389317651309 then
                if key < 1389250818419 then
                  1240
                else
                  3876
              else
                if key < 1389571825242 then
                  2094
                else
                  2834
            else
              if key < 1396705395485 then
                if key < 1391020266304 then
                  3268
                else
                  2500
              else
                if key < 1397158758273 then
                  2847
                else
                  2940
        else
          if key < 1407686153401 then
            if key < 1405569618382 then
              if key < 1402487918538 then
                if key < 1401625690864 then
                  3175
                else
                  3179
              else
                if key < 1405557085583 then
                  3576
                else
                  253
            else
              if key < 1407320572227 then
                if key < 1407052427432 then
                  4088
                else
                  142
              else
                if key < 1407414927767 then
                  3235
                else
                  2822
          else
            if key < 1407686153415 then
              if key < 1407686153403 then
                if key < 1407686153402 then
                  4209
                else
                  4209
              else
                if key < 1407686153404 then
                  4209
                else
                  4209
            else
              if key < 1407686153421 then
                if key < 1407686153420 then
                  4209
                else
                  4209
              else
                if key < 1407686153422 then
                  4209
                else
                  4209

private def bucket1 (key : Nat) : Nat :=
  if key < 1698208315917 then
    if key < 1585002758636 then
      if key < 1478096309651 then
        if key < 1439377076319 then
          if key < 1422958235519 then
            if key < 1421368778722 then
              if key < 1420030208051 then
                if key < 1416966161319 then
                  3978
                else
                  2132
              else
                if key < 1420075915404 then
                  2607
                else
                  738
            else
              if key < 1421647565855 then
                if key < 1421369940055 then
                  3389
                else
                  314
              else
                if key < 1422626241604 then
                  3971
                else
                  991
          else
            if key < 1436195427694 then
              if key < 1425557072152 then
                if key < 1424055886167 then
                  2626
                else
                  1294
              else
                if key < 1435647724733 then
                  2896
                else
                  3770
            else
              if key < 1437902123054 then
                if key < 1436317054151 then
                  1639
                else
                  958
              else
                if key < 1438692123882 then
                  2870
                else
                  3026
        else
          if key < 1467365373934 then
            if key < 1458041107692 then
              if key < 1444798000973 then
                if key < 1439621944038 then
                  573
                else
                  182
              else
                if key < 1454891283714 then
                  2428
                else
                  1793
            else
              if key < 1460039988886 then
                if key < 1458208779457 then
                  1393
                else
                  956
              else
                if key < 1460040650971 then
                  3417
                else
                  3666
          else
            if key < 1470291371291 then
              if key < 1468397604927 then
                if key < 1468050162132 then
                  567
                else
                  1435
              else
                if key < 1469192662727 then
                  2202
                else
                  1856
            else
              if key < 1475254481913 then
                if key < 1474375855913 then
                  1110
                else
                  979
              else
                if key < 1477322872608 then
                  155
                else
                  1850
      else
        if key < 1559591966923 then
          if key < 1478171705802 then
            if key < 1478096309665 then
              if key < 1478096309653 then
                if key < 1478096309652 then
                  4204
                else
                  4204
              else
                if key < 1478096309654 then
                  4204
                else
                  4204
            else
              if key < 1478096309671 then
                if key < 1478096309670 then
                  4204
                else
                  4204
              else
                if key < 1478096309672 then
                  4204
                else
                  4204
          else
            if key < 1491009939294 then
              if key < 1482510366304 then
                if key < 1481182294744 then
                  2045
                else
                  3072
              else
                if key < 1482876333016 then
                  3343
                else
                  1236
            else
              if key < 1492732726992 then
                if key < 1491961552895 then
                  937
                else
                  3270
              else
                if key < 1492865111058 then
                  2519
                else
                  1375
        else
          if key < 1575777084582 then
            if key < 1561434518316 then
              if key < 1559893442638 then
                if key < 1559784002915 then
                  3015
                else
                  2057
              else
                if key < 1561123619107 then
                  285
                else
                  892
            else
              if key < 1569693975142 then
                if key < 1562151997548 then
                  918
                else
                  3088
              else
                if key < 1573990981017 then
                  625
                else
                  3914
          else
            if key < 1581451612302 then
              if key < 1577493247316 then
                if key < 1576014958869 then
                  3872
                else
                  635
              else
                if key < 1578090258835 then
                  3735
                else
                  1403
            else
              if key < 1584074557598 then
                if key < 1581747122069 then
                  2060
                else
                  2813
              else
                if key < 1584690561101 then
                  1759
                else
                  1076
    else
      if key < 1669778423351 then
        if key < 1652297954521 then
          if key < 1650547494816 then
            if key < 1629136401203 then
              if key < 1619804242757 then
                if key < 1618838689920 then
                  4170
                else
                  739
              else
                if key < 1623922541288 then
                  1168
                else
                  4098
            else
              if key < 1646014899416 then
                if key < 1630021637054 then
                  2470
                else
                  767
              else
                if key < 1650285283791 then
                  1737
                else
                  3598
          else
            if key < 1652297954508 then
              if key < 1651741750676 then
                if key < 1650861100976 then
                  4030
                else
                  2452
              else
                if key < 1651835180960 then
                  3915
                else
                  1608
            else
              if key < 1652297954514 then
                if key < 1652297954509 then
                  4216
                else
                  4216
              else
                if key < 1652297954516 then
                  4216
                else
                  4216
        else
          if key < 1660633677696 then
            if key < 1652297954608 then
              if key < 1652297954604 then
                if key < 1652297954601 then
                  4216
                else
                  4216
              else
                if key < 1652297954605 then
                  4216
                else
                  4216
            else
              if key < 1654705688722 then
                if key < 1652297954614 then
                  4216
                else
                  4216
              else
                if key < 1658356595853 then
                  1154
                else
                  2755
          else
            if key < 1669778423264 then
              if key < 1669778423258 then
                if key < 1663889935040 then
                  3185
                else
                  1954
              else
                if key < 1669778423259 then
                  4219
                else
                  4219
            else
              if key < 1669778423271 then
                if key < 1669778423266 then
                  4219
                else
                  4219
              else
                if key < 1669778423326 then
                  4219
                else
                  4219
      else
        if key < 1671646023042 then
          if key < 1671646022580 then
            if key < 1669778423364 then
              if key < 1669778423355 then
                if key < 1669778423354 then
                  4219
                else
                  4219
              else
                if key < 1669778423358 then
                  4219
                else
                  4219
            else
              if key < 1671646022572 then
                if key < 1671646022546 then
                  4219
                else
                  4244
              else
                if key < 1671646022573 then
                  4244
                else
                  4244
          else
            if key < 1671646023022 then
              if key < 1671646022882 then
                if key < 1671646022609 then
                  4244
                else
                  4244
              else
                if key < 1671646023009 then
                  4244
                else
                  4244
            else
              if key < 1671646023026 then
                if key < 1671646023023 then
                  4244
                else
                  4244
              else
                if key < 1671646023029 then
                  4244
                else
                  4244
        else
          if key < 1689723216294 then
            if key < 1671705902763 then
              if key < 1671646023073 then
                if key < 1671646023070 then
                  4244
                else
                  4244
              else
                if key < 1671649779972 then
                  4244
                else
                  1926
            else
              if key < 1688504957619 then
                if key < 1688503547772 then
                  1132
                else
                  438
              else
                if key < 1688816083303 then
                  413
                else
                  96
          else
            if key < 1696322569742 then
              if key < 1695989872914 then
                if key < 1691751866296 then
                  91
                else
                  3134
              else
                if key < 1696073600698 then
                  1107
                else
                  89
            else
              if key < 1697910805553 then
                if key < 1696418155557 then
                  88
                else
                  293
              else
                if key < 1697925993164 then
                  571
                else
                  2033
  else
    if key < 2003329460558 then
      if key < 1804698384923 then
        if key < 1777153934701 then
          if key < 1760469486961 then
            if key < 1743841610336 then
              if key < 1701822431394 then
                if key < 1699417395707 then
                  92
                else
                  1292
              else
                if key < 1705235094645 then
                  569
                else
                  100
            else
              if key < 1759122135721 then
                if key < 1745098455704 then
                  3045
                else
                  765
              else
                if key < 1760418268269 then
                  2732
                else
                  2860
          else
            if key < 1771769713240 then
              if key < 1764198366585 then
                if key < 1763352939260 then
                  420
                else
                  2816
              else
                if key < 1768149936115 then
                  2656
                else
                  1866
            else
              if key < 1774214282394 then
                if key < 1774126344728 then
                  85
                else
                  1391
              else
                if key < 1776622177755 then
                  2954
                else
                  1972
        else
          if key < 1784134128476 then
            if key < 1779701805190 then
              if key < 1777252782452 then
                if key < 1777251498964 then
                  3689
                else
                  255
              else
                if key < 1779642321301 then
                  1981
                else
                  2760
            else
              if key < 1782796067077 then
                if key < 1781652233367 then
                  3609
                else
                  3571
              else
                if key < 1782877178319 then
                  3524
                else
                  4126
          else
            if key < 1796310900667 then
              if key < 1795491082633 then
                if key < 1784498353833 then
                  330
                else
                  3771
              else
                if key < 1795868395586 then
                  1978
                else
                  1679
            else
              if key < 1798201358235 then
                if key < 1796950920669 then
                  3352
                else
                  3248
              else
                if key < 1802897516546 then
                  2350
                else
                  87
      else
        if key < 1817850825988 then
          if key < 1810867610071 then
            if key < 1807101304022 then
              if key < 1806221846542 then
                if key < 1806141518566 then
                  2498
                else
                  99
              else
                if key < 1807073188664 then
                  95
                else
                  93
            else
              if key < 1809348919445 then
                if key < 1807765846733 then
                  97
                else
                  90
              else
                if key < 1810769885329 then
                  3570
                else
                  3493
          else
            if key < 1814773590355 then
              if key < 1813009508214 then
                if key < 1811005168898 then
                  98
                else
                  1838
              else
                if key < 1813881514473 then
                  2636
                else
                  2803
            else
              if key < 1817754368360 then
                if key < 1814903189726 then
                  2349
                else
                  4063
              else
                if key < 1817767459101 then
                  2625
                else
                  94
        else
          if key < 1990863051798 then
            if key < 1821120962914 then
              if key < 1819791611792 then
                if key < 1818571137110 then
                  86
                else
                  101
              else
                if key < 1819926391347 then
                  1766
                else
                  2520
            else
              if key < 1824118040211 then
                if key < 1821700455244 then
                  3409
                else
                  3305
              else
                if key < 1824296154101 then
                  3535
                else
                  463
          else
            if key < 1995306906986 then
              if key < 1994819848191 then
                if key < 1992948784770 then
                  2727
                else
                  3885
              else
                if key < 1994975349277 then
                  2889
                else
                  3927
            else
              if key < 1997176593055 then
                if key < 1996880223634 then
                  1342
                else
                  1103
              else
                if key < 2001603852151 then
                  3083
                else
                  1746
    else
      if key < 2049646709015 then
        if key < 2033174434652 then
          if key < 2016205632392 then
            if key < 2008758638701 then
              if key < 2004007582910 then
                if key < 2003360763227 then
                  2145
                else
                  1670
              else
                if key < 2007621737267 then
                  1503
                else
                  1845
            else
              if key < 2009412474489 then
                if key < 2008916615332 then
                  598
                else
                  2526
              else
                if key < 2010626649273 then
                  2289
                else
                  2187
          else
            if key < 2027396051816 then
              if key < 2019881975573 then
                if key < 2017362722413 then
                  2294
                else
                  1678
              else
                if key < 2027299201298 then
                  3144
                else
                  1790
            else
              if key < 2030135008347 then
                if key < 2028671071322 then
                  210
                else
                  1354
              else
                if key < 2033174434651 then
                  3813
                else
                  4211
        else
          if key < 2037852374021 then
            if key < 2033174434670 then
              if key < 2033174434654 then
                if key < 2033174434653 then
                  4211
                else
                  4211
              else
                if key < 2033174434665 then
                  4211
                else
                  4211
            else
              if key < 2033174434672 then
                if key < 2033174434671 then
                  4211
                else
                  4211
              else
                if key < 2035101202209 then
                  4211
                else
                  2885
          else
            if key < 2041856780203 then
              if key < 2041213253696 then
                if key < 2040482337359 then
                  4017
                else
                  1239
              else
                if key < 2041420561798 then
                  2375
                else
                  2712
            else
              if key < 2046041814514 then
                if key < 2043340968052 then
                  2184
                else
                  2866
              else
                if key < 2046073129802 then
                  866
                else
                  2665
      else
        if key < 2117199087948 then
          if key < 2108224400985 then
            if key < 2069479545422 then
              if key < 2054617272390 then
                if key < 2051163352633 then
                  1431
                else
                  1527
              else
                if key < 2054640811346 then
                  1404
                else
                  1596
            else
              if key < 2069786291508 then
                if key < 2069522545802 then
                  2203
                else
                  3155
              else
                if key < 2073101233047 then
                  3994
                else
                  3308
          else
            if key < 2112495776138 then
              if key < 2111411889705 then
                if key < 2109879995388 then
                  557
                else
                  504
              else
                if key < 2111417799519 then
                  391
                else
                  2391
            else
              if key < 2115702523791 then
                if key < 2112691623319 then
                  1159
                else
                  3153
              else
                if key < 2117198916520 then
                  828
                else
                  288
        else
          if key < 2123270872172 then
            if key < 2122092045952 then
              if key < 2118577399402 then
                if key < 2117647132354 then
                  2125
                else
                  660
              else
                if key < 2119818544797 then
                  1319
                else
                  3323
            else
              if key < 2123030901351 then
                if key < 2122163911446 then
                  1914
                else
                  3412
              else
                if key < 2123075715336 then
                  1244
                else
                  776
          else
            if key < 2147344475297 then
              if key < 2145038196322 then
                if key < 2143341942290 then
                  2387
                else
                  568
              else
                if key < 2146563799648 then
                  837
                else
                  1279
            else
              if key < 2148903065210 then
                if key < 2148727684730 then
                  3825
                else
                  3037
              else
                if key < 2150492837286 then
                  1708
                else
                  3473

private def bucket2 (key : Nat) : Nat :=
  if key < 2507478744233 then
    if key < 2241361592464 then
      if key < 2199161025732 then
        if key < 2187327997230 then
          if key < 2170295731051 then
            if key < 2165362192639 then
              if key < 2156417371667 then
                if key < 2154938372584 then
                  4075
                else
                  3319
              else
                if key < 2160126028484 then
                  3793
                else
                  3444
            else
              if key < 2168999910759 then
                if key < 2165369443420 then
                  260
                else
                  2301
              else
                if key < 2169120063461 then
                  2754
                else
                  3275
          else
            if key < 2184488129940 then
              if key < 2183084075386 then
                if key < 2180250112694 then
                  4079
                else
                  1130
              else
                if key < 2183651045141 then
                  2773
                else
                  1969
            else
              if key < 2185598914885 then
                if key < 2185490505720 then
                  273
                else
                  1959
              else
                if key < 2186129809701 then
                  353
                else
                  2651
        else
          if key < 2194881966519 then
            if key < 2191581120551 then
              if key < 2187942228639 then
                if key < 2187588523797 then
                  2516
                else
                  1138
              else
                if key < 2190384504958 then
                  411
                else
                  1158
            else
              if key < 2193743988070 then
                if key < 2191981750964 then
                  3682
                else
                  2344
              else
                if key < 2193754213798 then
                  683
                else
                  1601
          else
            if key < 2199161020923 then
              if key < 2195405883957 then
                if key < 2194986548335 then
                  785
                else
                  3303
              else
                if key < 2195903735477 then
                  196
                else
                  3019
            else
              if key < 2199161024639 then
                if key < 2199161021388 then
                  4295
                else
                  4290
              else
                if key < 2199161024767 then
                  4288
                else
                  4287
      else
        if key < 2208444200383 then
          if key < 2199161081826 then
            if key < 2199161080994 then
              if key < 2199161063396 then
                if key < 2199161029330 then
                  4291
                else
                  4299
              else
                if key < 2199161079333 then
                  4284
                else
                  4286
            else
              if key < 2199161081471 then
                if key < 2199161081035 then
                  4298
                else
                  4294
              else
                if key < 2199161081485 then
                  4292
                else
                  4296
          else
            if key < 2199161087358 then
              if key < 2199161086946 then
                if key < 2199161083414 then
                  4289
                else
                  4297
              else
                if key < 2199161086989 then
                  4293
                else
                  4285
            else
              if key < 2200850477941 then
                if key < 2199335268948 then
                  4300
                else
                  1078
              else
                if key < 2203803336926 then
                  140
                else
                  3659
        else
          if key < 2230604567827 then
            if key < 2217302610345 then
              if key < 2208772309586 then
                if key < 2208475252983 then
                  1609
                else
                  2365
              else
                if key < 2216156334917 then
                  1092
                else
                  2551
            else
              if key < 2221159329961 then
                if key < 2218368698353 then
                  4147
                else
                  532
              else
                if key < 2229849497566 then
                  2270
                else
                  2120
          else
            if key < 2233237847419 then
              if key < 2232086540440 then
                if key < 2231971608389 then
                  2748
                else
                  139
              else
                if key < 2232502820880 then
                  1871
                else
                  662
            else
              if key < 2240265849009 then
                if key < 2234969487169 then
                  248
                else
                  2938
              else
                if key < 2240533088184 then
                  968
                else
                  208
    else
      if key < 2423474782402 then
        if key < 2348133412695 then
          if key < 2323544344822 then
            if key < 2253151309820 then
              if key < 2243919835365 then
                if key < 2242173736047 then
                  2334
                else
                  2491
              else
                if key < 2245159253351 then
                  344
                else
                  1797
            else
              if key < 2254913693896 then
                if key < 2253958761176 then
                  895
                else
                  2890
              else
                if key < 2255647608679 then
                  4004
                else
                  3313
          else
            if key < 2343307723633 then
              if key < 2331951744048 then
                if key < 2323994591757 then
                  3662
                else
                  773
              else
                if key < 2338487979302 then
                  3171
                else
                  3370
            else
              if key < 2347554263572 then
                if key < 2345736688795 then
                  1847
                else
                  2592
              else
                if key < 2347793393611 then
                  2168
                else
                  945
        else
          if key < 2412609112694 then
            if key < 2358572023788 then
              if key < 2353983815423 then
                if key < 2351941969728 then
                  1202
                else
                  1369
              else
                if key < 2354658955351 then
                  2436
                else
                  1703
            else
              if key < 2370332454335 then
                if key < 2368536310765 then
                  3011
                else
                  3851
              else
                if key < 2378042542088 then
                  3983
                else
                  2714
          else
            if key < 2418158920759 then
              if key < 2414460676388 then
                if key < 2412678063867 then
                  4123
                else
                  3998
              else
                if key < 2415028212642 then
                  594
                else
                  3458
            else
              if key < 2423367445892 then
                if key < 2420844494040 then
                  3816
                else
                  1153
              else
                if key < 2423474782309 then
                  3674
                else
                  4278
      else
        if key < 2425335024636 then
          if key < 2423474794332 then
            if key < 2423474783991 then
              if key < 2423474783078 then
                if key < 2423474783052 then
                  4273
                else
                  4271
              else
                if key < 2423474783271 then
                  4270
                else
                  4274
            else
              if key < 2423474793991 then
                if key < 2423474790804 then
                  4282
                else
                  4267
              else
                if key < 2423474794323 then
                  4269
                else
                  4281
          else
            if key < 2423474794807 then
              if key < 2423474794422 then
                if key < 2423474794419 then
                  4277
                else
                  4275
              else
                if key < 2423474794490 then
                  4279
                else
                  4272
            else
              if key < 2423474795522 then
                if key < 2423474795514 then
                  4280
                else
                  4276
              else
                if key < 2423474795596 then
                  4268
                else
                  4283
        else
          if key < 2452766857323 then
            if key < 2430501084861 then
              if key < 2428238432527 then
                if key < 2427022817401 then
                  1020
                else
                  648
              else
                if key < 2428726381597 then
                  1680
                else
                  1676
            else
              if key < 2432399536213 then
                if key < 2431756770509 then
                  622
                else
                  2247
              else
                if key < 2451090875970 then
                  2084
                else
                  4132
          else
            if key < 2460860304164 then
              if key < 2458870922603 then
                if key < 2458566555570 then
                  687
                else
                  786
              else
                if key < 2458906958190 then
                  2722
                else
                  1087
            else
              if key < 2467689880289 then
                if key < 2464773137858 then
                  2196
                else
                  1721
              else
                if key < 2505875908329 then
                  143
                else
                  1211
  else
    if key < 2653277660830 then
      if key < 2570650810839 then
        if key < 2535549126278 then
          if key < 2523362864665 then
            if key < 2513646127985 then
              if key < 2508135427420 then
                if key < 2507719983261 then
                  492
                else
                  1709
              else
                if key < 2509661509008 then
                  999
                else
                  1349
            else
              if key < 2521280128323 then
                if key < 2514290395477 then
                  4057
                else
                  4150
              else
                if key < 2521693565952 then
                  3945
                else
                  1508
          else
            if key < 2529465904042 then
              if key < 2528729384701 then
                if key < 2524341927941 then
                  3844
                else
                  2007
              else
                if key < 2529242510397 then
                  3647
                else
                  3432
            else
              if key < 2530246341913 then
                if key < 2529690961394 then
                  1547
                else
                  766
              else
                if key < 2530730840919 then
                  4104
                else
                  1441
        else
          if key < 2549226822167 then
            if key < 2538375706578 then
              if key < 2536399772914 then
                if key < 2535814181741 then
                  671
                else
                  3703
              else
                if key < 2537086841288 then
                  3405
                else
                  4111
            else
              if key < 2545625598161 then
                if key < 2538410473554 then
                  1432
                else
                  3636
              else
                if key < 2545977883414 then
                  1554
                else
                  4026
          else
            if key < 2566758423864 then
              if key < 2561379967110 then
                if key < 2560647394230 then
                  3533
                else
                  2359
              else
                if key < 2561432366326 then
                  2429
                else
                  2337
            else
              if key < 2568216331761 then
                if key < 2568156554330 then
                  1459
                else
                  2962
              else
                if key < 2569118803338 then
                  2976
                else
                  385
      else
        if key < 2618697976107 then
          if key < 2587212979523 then
            if key < 2576263115404 then
              if key < 2572295650429 then
                if key < 2572233168223 then
                  2241
                else
                  4027
              else
                if key < 2573432260733 then
                  2473
                else
                  3916
            else
              if key < 2579910571136 then
                if key < 2576388810817 then
                  1753
                else
                  3574
              else
                if key < 2581437373847 then
                  4179
                else
                  2504
          else
            if key < 2604440477446 then
              if key < 2601186899705 then
                if key < 2600797217789 then
                  3526
                else
                  2566
              else
                if key < 2603568270110 then
                  1512
                else
                  801
            else
              if key < 2614055900491 then
                if key < 2612774574733 then
                  572
                else
                  2117
              else
                if key < 2617753290211 then
                  1658
                else
                  207
        else
          if key < 2641078785664 then
            if key < 2626436630114 then
              if key < 2621719465445 then
                if key < 2618824854110 then
                  3148
                else
                  1343
              else
                if key < 2622171544315 then
                  3022
                else
                  2711
            else
              if key < 2629671649651 then
                if key < 2628120754923 then
                  675
                else
                  3245
              else
                if key < 2630254576663 then
                  3455
                else
                  3730
          else
            if key < 2652533324433 then
              if key < 2649855767098 then
                if key < 2648520166548 then
                  1649
                else
                  3946
              else
                if key < 2652533324430 then
                  2129
                else
                  4186
            else
              if key < 2652940087103 then
                if key < 2652533324434 then
                  4186
                else
                  4186
              else
                if key < 2652999724320 then
                  2140
                else
                  440
    else
      if key < 2725004259558 then
        if key < 2717959853857 then
          if key < 2697247775352 then
            if key < 2687823076986 then
              if key < 2687420960066 then
                if key < 2653278079608 then
                  3862
                else
                  1617
              else
                if key < 2687729173703 then
                  2611
                else
                  1650
            else
              if key < 2692425060863 then
                if key < 2689585822084 then
                  923
                else
                  1939
              else
                if key < 2694229428458 then
                  1068
                else
                  3973
          else
            if key < 2717959849048 then
              if key < 2712285757413 then
                if key < 2711382547980 then
                  1470
                else
                  1823
              else
                if key < 2717390873701 then
                  3113
                else
                  1506
            else
              if key < 2717959852764 then
                if key < 2717959849513 then
                  4295
                else
                  4290
              else
                if key < 2717959852892 then
                  4288
                else
                  4287
        else
          if key < 2717959911539 then
            if key < 2717959909160 then
              if key < 2717959907458 then
                if key < 2717959857455 then
                  4291
                else
                  4299
              else
                if key < 2717959909119 then
                  4286
                else
                  4298
            else
              if key < 2717959909610 then
                if key < 2717959909596 then
                  4294
                else
                  4292
              else
                if key < 2717959909951 then
                  4296
                else
                  4289
          else
            if key < 2718070454766 then
              if key < 2717959915114 then
                if key < 2717959915071 then
                  4297
                else
                  4293
              else
                if key < 2717959915483 then
                  4285
                else
                  4300
            else
              if key < 2719598013529 then
                if key < 2718937238857 then
                  1924
                else
                  1910
              else
                if key < 2721723939161 then
                  2297
                else
                  1133
      else
        if key < 2920860982258 then
          if key < 2906205775270 then
            if key < 2735053341934 then
              if key < 2729093313601 then
                if key < 2728720004596 then
                  1818
                else
                  3094
              else
                if key < 2729567223835 then
                  2891
                else
                  2767
            else
              if key < 2736722219473 then
                if key < 2735313619911 then
                  3238
                else
                  2363
              else
                if key < 2739418333167 then
                  774
                else
                  897
          else
            if key < 2913555532740 then
              if key < 2911658910827 then
                if key < 2909110697097 then
                  2214
                else
                  672
              else
                if key < 2912543120114 then
                  841
                else
                  1875
            else
              if key < 2918194262211 then
                if key < 2917916383664 then
                  2299
                else
                  1796
              else
                if key < 2919454314885 then
                  2663
                else
                  620
        else
          if key < 2949787232141 then
            if key < 2933187224795 then
              if key < 2926797482569 then
                if key < 2924994893977 then
                  1772
                else
                  3030
              else
                if key < 2932961217007 then
                  2898
                else
                  2597
            else
              if key < 2946832465805 then
                if key < 2942540087321 then
                  2448
                else
                  1593
              else
                if key < 2949761097242 then
                  650
                else
                  730
          else
            if key < 2954459207632 then
              if key < 2951388077055 then
                if key < 2949861071178 then
                  1077
                else
                  1851
              else
                if key < 2951574071508 then
                  1987
                else
                  874
            else
              if key < 2956986057152 then
                if key < 2954575540834 then
                  960
                else
                  2987
              else
                if key < 2962355788610 then
                  2471
                else
                  3044

private def bucket3 (key : Nat) : Nat :=
  if key < 3271880543345 then
    if key < 3139507572022 then
      if key < 3003308779971 then
        if key < 3001881005051 then
          if key < 2981092230979 then
            if key < 2971600068611 then
              if key < 2969894273084 then
                if key < 2969893698351 then
                  860
                else
                  258
              else
                if key < 2970425998672 then
                  4018
                else
                  2217
            else
              if key < 2971976216008 then
                if key < 2971830713638 then
                  2759
                else
                  1255
              else
                if key < 2979660518961 then
                  3132
                else
                  2689
          else
            if key < 2986944966758 then
              if key < 2983467831054 then
                if key < 2981388112272 then
                  1057
                else
                  980
              else
                if key < 2985182474470 then
                  2991
                else
                  2775
            else
              if key < 2997394892765 then
                if key < 2992765998338 then
                  3495
                else
                  1029
              else
                if key < 2997640884797 then
                  1896
                else
                  3941
        else
          if key < 3003308778698 then
            if key < 3003308767453 then
              if key < 3003308766777 then
                if key < 3003308766684 then
                  821
                else
                  4278
              else
                if key < 3003308767427 then
                  4273
                else
                  4271
            else
              if key < 3003308775179 then
                if key < 3003308767646 then
                  4270
                else
                  4274
              else
                if key < 3003308778366 then
                  4267
                else
                  4269
          else
            if key < 3003308778865 then
              if key < 3003308778794 then
                if key < 3003308778707 then
                  4281
                else
                  4277
              else
                if key < 3003308778797 then
                  4275
                else
                  4279
            else
              if key < 3003308779889 then
                if key < 3003308779182 then
                  4272
                else
                  4280
              else
                if key < 3003308779897 then
                  4276
                else
                  4268
      else
        if key < 3099224158490 then
          if key < 3086520190183 then
            if key < 3007646059946 then
              if key < 3003863420742 then
                if key < 3003399829152 then
                  4283
                else
                  1771
              else
                if key < 3007026616323 then
                  1711
                else
                  3058
            else
              if key < 3008220912211 then
                if key < 3008026893339 then
                  1038
                else
                  3226
              else
                if key < 3085187057203 then
                  2014
                else
                  1698
          else
            if key < 3094768832977 then
              if key < 3087979435336 then
                if key < 3087948383807 then
                  372
                else
                  2477
              else
                if key < 3087981580714 then
                  3199
                else
                  2042
            else
              if key < 3096492612322 then
                if key < 3095791458058 then
                  4157
                else
                  579
              else
                if key < 3098678533357 then
                  4032
                else
                  3806
        else
          if key < 3116714714151 then
            if key < 3105609150269 then
              if key < 3102482778536 then
                if key < 3101446010835 then
                  3017
                else
                  1565
              else
                if key < 3103839185711 then
                  3819
                else
                  1394
            else
              if key < 3107857329241 then
                if key < 3107398623152 then
                  1499
                else
                  2466
              else
                if key < 3110159438538 then
                  3542
                else
                  3632
          else
            if key < 3124554868153 then
              if key < 3123635849326 then
                if key < 3119830709755 then
                  4064
                else
                  535
              else
                if key < 3124467987234 then
                  3214
                else
                  2591
            else
              if key < 3139177432728 then
                if key < 3131633021445 then
                  2486
                else
                  1069
              else
                if key < 3139421057322 then
                  1925
                else
                  3648
    else
      if key < 3160541733041 then
        if key < 3160476206461 then
          if key < 3148906867763 then
            if key < 3146571110673 then
              if key < 3145035882261 then
                if key < 3141057925335 then
                  649
                else
                  628
              else
                if key < 3146100693451 then
                  3137
                else
                  2977
            else
              if key < 3148484169330 then
                if key < 3148336239555 then
                  3949
                else
                  560
              else
                if key < 3148771213485 then
                  3782
                else
                  986
          else
            if key < 3155246331680 then
              if key < 3153190379769 then
                if key < 3149868486792 then
                  1642
                else
                  653
              else
                if key < 3153294231442 then
                  3669
                else
                  3602
            else
              if key < 3157888918933 then
                if key < 3156815277704 then
                  3492
                else
                  641
              else
                if key < 3159254650902 then
                  3828
                else
                  2577
        else
          if key < 3160476208866 then
            if key < 3160476206654 then
              if key < 3160476206610 then
                if key < 3160476206480 then
                  4261
                else
                  4256
              else
                if key < 3160476206615 then
                  4254
                else
                  4253
            else
              if key < 3160476208798 then
                if key < 3160476206798 then
                  4257
                else
                  4265
              else
                if key < 3160476208864 then
                  4252
                else
                  4264
          else
            if key < 3160476208961 then
              if key < 3160476208884 then
                if key < 3160476208883 then
                  4260
                else
                  4258
              else
                if key < 3160476208898 then
                  4262
                else
                  4255
            else
              if key < 3160476209104 then
                if key < 3160476209102 then
                  4263
                else
                  4259
              else
                if key < 3160476209119 then
                  4251
                else
                  4266
      else
        if key < 3267276259014 then
          if key < 3221524458927 then
            if key < 3217703930511 then
              if key < 3214165317736 then
                if key < 3170944233258 then
                  2263
                else
                  2655
              else
                if key < 3215200990134 then
                  2158
                else
                  295
            else
              if key < 3220669561823 then
                if key < 3218563715116 then
                  4168
                else
                  204
              else
                if key < 3221237045521 then
                  1188
                else
                  2340
          else
            if key < 3228121512853 then
              if key < 3224956813611 then
                if key < 3224405533078 then
                  3774
                else
                  441
              else
                if key < 3227691257222 then
                  3523
                else
                  2612
            else
              if key < 3267276255298 then
                if key < 3233514034605 then
                  3081
                else
                  3850
              else
                if key < 3267276255763 then
                  4295
                else
                  4290
        else
          if key < 3267276315846 then
            if key < 3267276297771 then
              if key < 3267276260107 then
                if key < 3267276259142 then
                  4288
                else
                  4287
              else
                if key < 3267276263705 then
                  4291
                else
                  4299
            else
              if key < 3267276315369 then
                if key < 3267276313708 then
                  4284
                else
                  4286
              else
                if key < 3267276315410 then
                  4298
                else
                  4294
          else
            if key < 3267276321364 then
              if key < 3267276317789 then
                if key < 3267276315860 then
                  4292
                else
                  4296
              else
                if key < 3267276321321 then
                  4297
                else
                  4293
            else
              if key < 3268967037922 then
                if key < 3267276321733 then
                  4285
                else
                  4300
              else
                if key < 3270150606944 then
                  2266
                else
                  989
  else
    if key < 3366410885821 then
      if key < 3309857602147 then
        if key < 3302381040804 then
          if key < 3299110632279 then
            if key < 3285453786133 then
              if key < 3284379055230 then
                if key < 3276261509080 then
                  2165
                else
                  593
              else
                if key < 3284561466166 then
                  1623
                else
                  1825
            else
              if key < 3286392454785 then
                if key < 3285616104476 then
                  194
                else
                  1139
              else
                if key < 3286394618508 then
                  1569
                else
                  1916
          else
            if key < 3302381033052 then
              if key < 3302381032309 then
                if key < 3300653366641 then
                  1777
                else
                  1187
              else
                if key < 3302381032402 then
                  4278
                else
                  4273
            else
              if key < 3302381033271 then
                if key < 3302381033078 then
                  4271
                else
                  4270
              else
                if key < 3302381033991 then
                  4274
                else
                  4282
        else
          if key < 3302381045522 then
            if key < 3302381044419 then
              if key < 3302381044323 then
                if key < 3302381043991 then
                  4267
                else
                  4269
              else
                if key < 3302381044332 then
                  4281
                else
                  4277
            else
              if key < 3302381044490 then
                if key < 3302381044422 then
                  4275
                else
                  4279
              else
                if key < 3302381044807 then
                  4272
                else
                  4280
          else
            if key < 3304652759729 then
              if key < 3302455382296 then
                if key < 3302381045596 then
                  4268
                else
                  4283
              else
                if key < 3304607782978 then
                  2047
                else
                  283
            else
              if key < 3307560131444 then
                if key < 3307428455866 then
                  2063
                else
                  2105
              else
                if key < 3309068099441 then
                  4129
                else
                  1929
      else
        if key < 3349895932910 then
          if key < 3340801713960 then
            if key < 3320855831457 then
              if key < 3311942240097 then
                if key < 3310467211761 then
                  250
                else
                  4171
              else
                if key < 3313850415183 then
                  2789
                else
                  3447
            else
              if key < 3332231159923 then
                if key < 3330299252132 then
                  486
                else
                  580
              else
                if key < 3339714471604 then
                  1543
                else
                  3074
          else
            if key < 3346037221278 then
              if key < 3343916664522 then
                if key < 3340853831834 then
                  3152
                else
                  3029
              else
                if key < 3345292370479 then
                  3957
                else
                  1781
            else
              if key < 3347354151834 then
                if key < 3346039732697 then
                  151
                else
                  2326
              else
                if key < 3347549849472 then
                  570
                else
                  2736
        else
          if key < 3366410615401 then
            if key < 3366410575691 then
              if key < 3363727162933 then
                if key < 3350186161776 then
                  3328
                else
                  2946
              else
                if key < 3366410573369 then
                  3708
                else
                  4312
            else
              if key < 3366410592585 then
                if key < 3366410591948 then
                  4307
                else
                  4305
              else
                if key < 3366410597413 then
                  4304
                else
                  4308
          else
            if key < 3366410873927 then
              if key < 3366410865417 then
                if key < 3366410785730 then
                  4316
                else
                  4301
              else
                if key < 3366410873722 then
                  4303
                else
                  4315
            else
              if key < 3366410876179 then
                if key < 3366410876107 then
                  4311
                else
                  4309
              else
                if key < 3366410877880 then
                  4313
                else
                  4306
    else
      if key < 3465665602609 then
        if key < 3405187333486 then
          if key < 3371047180682 then
            if key < 3368448610360 then
              if key < 3366410903698 then
                if key < 3366410903484 then
                  4314
                else
                  4310
              else
                if key < 3366410905542 then
                  4302
                else
                  4317
            else
              if key < 3370501512733 then
                if key < 3368869286173 then
                  522
                else
                  3219
              else
                if key < 3371017349645 then
                  1056
                else
                  369
          else
            if key < 3383651309522 then
              if key < 3381792782735 then
                if key < 3373008893545 then
                  2605
                else
                  2238
              else
                if key < 3382196705101 then
                  2415
                else
                  3777
            else
              if key < 3403885799107 then
                if key < 3385451377019 then
                  3023
                else
                  1500
              else
                if key < 3404763306920 then
                  1597
                else
                  1178
        else
          if key < 3453445086778 then
            if key < 3410702280296 then
              if key < 3407685993603 then
                if key < 3407180737301 then
                  746
                else
                  3704
              else
                if key < 3409152683805 then
                  710
                else
                  316
            else
              if key < 3412916631528 then
                if key < 3412400161102 then
                  3159
                else
                  4159
              else
                if key < 3450275719755 then
                  1054
                else
                  1988
          else
            if key < 3457803972472 then
              if key < 3455111450673 then
                if key < 3455003270735 then
                  2949
                else
                  3522
              else
                if key < 3457161084948 then
                  682
                else
                  1252
            else
              if key < 3459995400540 then
                if key < 3459986651632 then
                  3663
                else
                  2407
              else
                if key < 3461371006457 then
                  949
                else
                  575
      else
        if key < 3497700555567 then
          if key < 3487773013184 then
            if key < 3484168212261 then
              if key < 3476639338553 then
                if key < 3473301488979 then
                  3073
                else
                  1280
              else
                if key < 3483025740054 then
                  2070
                else
                  3989
            else
              if key < 3484734947292 then
                if key < 3484236147221 then
                  2544
                else
                  921
              else
                if key < 3485501828821 then
                  3295
                else
                  1714
          else
            if key < 3489334793461 then
              if key < 3489060289455 then
                if key < 3488547907388 then
                  3280
                else
                  2613
              else
                if key < 3489309513513 then
                  2467
                else
                  3722
            else
              if key < 3490493901491 then
                if key < 3489474930054 then
                  1434
                else
                  899
              else
                if key < 3490652717279 then
                  2812
                else
                  1276
        else
          if key < 3499563579576 then
            if key < 3499563579509 then
              if key < 3498013489326 then
                if key < 3497814112170 then
                  1710
                else
                  833
              else
                if key < 3499563579508 then
                  188
                else
                  4229
            else
              if key < 3499563579516 then
                if key < 3499563579514 then
                  4229
                else
                  4229
              else
                if key < 3499563579521 then
                  4229
                else
                  4229
          else
            if key < 3499563579614 then
              if key < 3499563579604 then
                if key < 3499563579601 then
                  4229
                else
                  4229
              else
                if key < 3499563579605 then
                  4229
                else
                  4229
            else
              if key < 3500760689960 then
                if key < 3500127606515 then
                  4229
                else
                  930
              else
                if key < 3502755744948 then
                  1490
                else
                  167

private def bucket4 (key : Nat) : Nat :=
  if key < 4065645137790 then
    if key < 3644177908078 then
      if key < 3589529420954 then
        if key < 3558763231459 then
          if key < 3537178773054 then
            if key < 3526400524338 then
              if key < 3516317915901 then
                if key < 3502891558948 then
                  2130
                else
                  3382
              else
                if key < 3522175461351 then
                  175
                else
                  2762
            else
              if key < 3527116166526 then
                if key < 3526412779492 then
                  453
                else
                  340
              else
                if key < 3530423680972 then
                  1027
                else
                  2066
          else
            if key < 3542287973889 then
              if key < 3542068137153 then
                if key < 3541834404901 then
                  1201
                else
                  3230
              else
                if key < 3542103857728 then
                  656
                else
                  2859
            else
              if key < 3552960729861 then
                if key < 3545620739151 then
                  4020
                else
                  2545
              else
                if key < 3554293276669 then
                  163
                else
                  2888
        else
          if key < 3568305416779 then
            if key < 3565027944488 then
              if key < 3561874425585 then
                if key < 3559224909733 then
                  1067
                else
                  2278
              else
                if key < 3564722908642 then
                  459
                else
                  1551
            else
              if key < 3565568058827 then
                if key < 3565109011946 then
                  3267
                else
                  1346
              else
                if key < 3566368805697 then
                  2459
                else
                  2110
          else
            if key < 3576137077446 then
              if key < 3573348798154 then
                if key < 3571941966672 then
                  2657
                else
                  3925
              else
                if key < 3573460278369 then
                  697
                else
                  2281
            else
              if key < 3581900651665 then
                if key < 3577793629484 then
                  3212
                else
                  2774
              else
                if key < 3589286196205 then
                  3363
                else
                  3798
      else
        if key < 3597487927648 then
          if key < 3597487925404 then
            if key < 3597195733486 then
              if key < 3591208156988 then
                if key < 3590316584948 then
                  2118
                else
                  595
              else
                if key < 3594131501647 then
                  320
                else
                  1966
            else
              if key < 3597487925230 then
                if key < 3597487925211 then
                  3156
                else
                  4261
              else
                if key < 3597487925360 then
                  4256
                else
                  4254
          else
            if key < 3597487927614 then
              if key < 3597487926910 then
                if key < 3597487925548 then
                  4257
                else
                  4265
              else
                if key < 3597487927548 then
                  4250
                else
                  4252
            else
              if key < 3597487927633 then
                if key < 3597487927616 then
                  4264
                else
                  4260
              else
                if key < 3597487927634 then
                  4258
                else
                  4262
        else
          if key < 3637002665327 then
            if key < 3597487927869 then
              if key < 3597487927852 then
                if key < 3597487927711 then
                  4255
                else
                  4263
              else
                if key < 3597487927854 then
                  4259
                else
                  4251
            else
              if key < 3633889904161 then
                if key < 3599107330190 then
                  4266
                else
                  3724
              else
                if key < 3634465186307 then
                  890
                else
                  1611
          else
            if key < 3642371833796 then
              if key < 3641935130713 then
                if key < 3641465486192 then
                  2347
                else
                  311
              else
                if key < 3641998482209 then
                  668
                else
                  2586
            else
              if key < 3644177907402 then
                if key < 3643532940076 then
                  2352
                else
                  2916
              else
                if key < 3644177908052 then
                  4273
                else
                  4271
    else
      if key < 4051622357207 then
        if key < 3645886959588 then
          if key < 3644177919422 then
            if key < 3644177918991 then
              if key < 3644177908991 then
                if key < 3644177908271 then
                  4270
                else
                  4274
              else
                if key < 3644177915804 then
                  4282
                else
                  4267
            else
              if key < 3644177919332 then
                if key < 3644177919323 then
                  4269
                else
                  4281
              else
                if key < 3644177919419 then
                  4277
                else
                  4275
          else
            if key < 3644177920522 then
              if key < 3644177919807 then
                if key < 3644177919490 then
                  4279
                else
                  4272
              else
                if key < 3644177920514 then
                  4280
                else
                  4276
            else
              if key < 3644271843070 then
                if key < 3644177920596 then
                  4268
                else
                  4283
              else
                if key < 3645674912836 then
                  1960
                else
                  1166
        else
          if key < 4039565751054 then
            if key < 4033258744804 then
              if key < 3647744776633 then
                if key < 3646041435036 then
                  1199
                else
                  3901
              else
                if key < 3649612864153 then
                  1446
                else
                  3627
            else
              if key < 4039115065827 then
                if key < 4034825344720 then
                  304
                else
                  4139
              else
                if key < 4039141684730 then
                  3281
                else
                  3841
          else
            if key < 4051621756104 then
              if key < 4048600458829 then
                if key < 4046983028838 then
                  291
                else
                  1215
              else
                if key < 4049185815339 then
                  393
                else
                  2852
            else
              if key < 4051622220585 then
                if key < 4051621814160 then
                  4346
                else
                  4341
              else
                if key < 4051622236519 then
                  4339
                else
                  4338
      else
        if key < 4054475483042 then
          if key < 4051629368889 then
            if key < 4051629264932 then
              if key < 4051627065136 then
                if key < 4051622806921 then
                  4342
                else
                  4350
              else
                if key < 4051629057316 then
                  4335
                else
                  4337
            else
              if key < 4051629324559 then
                if key < 4051629270073 then
                  4349
                else
                  4345
              else
                if key < 4051629326358 then
                  4343
                else
                  4347
          else
            if key < 4051630060427 then
              if key < 4051630008992 then
                if key < 4051629567402 then
                  4340
                else
                  4348
              else
                if key < 4051630014327 then
                  4344
                else
                  4336
            else
              if key < 4053511411298 then
                if key < 4051792337271 then
                  4351
                else
                  1351
              else
                if key < 4053570872888 then
                  1595
                else
                  1573
        else
          if key < 4062302481734 then
            if key < 4057474461333 then
              if key < 4056812914886 then
                if key < 4055311186211 then
                  1230
                else
                  726
              else
                if key < 4056910715054 then
                  4166
                else
                  1671
            else
              if key < 4061201607221 then
                if key < 4060187630910 then
                  1299
                else
                  2192
              else
                if key < 4061732848896 then
                  1782
                else
                  3502
          else
            if key < 4065645137776 then
              if key < 4063801863070 then
                if key < 4062345061426 then
                  2233
                else
                  2276
              else
                if key < 4065616038058 then
                  3751
                else
                  472
            else
              if key < 4065645137778 then
                if key < 4065645137777 then
                  4207
                else
                  4207
              else
                if key < 4065645137779 then
                  4207
                else
                  4207
  else
    if key < 4149038446177 then
      if key < 4103656865819 then
        if key < 4091154026382 then
          if key < 4073089131767 then
            if key < 4065651284233 then
              if key < 4065645137796 then
                if key < 4065645137795 then
                  4207
                else
                  4207
              else
                if key < 4065645137797 then
                  4207
                else
                  4207
            else
              if key < 4070381783380 then
                if key < 4068331597259 then
                  447
                else
                  707
              else
                if key < 4072796669179 then
                  2345
                else
                  2910
          else
            if key < 4086079440865 then
              if key < 4085049555866 then
                if key < 4073429426334 then
                  3590
                else
                  130
              else
                if key < 4086069954110 then
                  161
                else
                  3727
            else
              if key < 4090718882242 then
                if key < 4087273809610 then
                  329
                else
                  720
              else
                if key < 4090738072096 then
                  2018
                else
                  664
        else
          if key < 4096234496305 then
            if key < 4095811189301 then
              if key < 4092803370146 then
                if key < 4092611630673 then
                  1416
                else
                  2817
              else
                if key < 4095808682741 then
                  3251
                else
                  236
            else
              if key < 4096161380070 then
                if key < 4096107751111 then
                  4071
                else
                  125
              else
                if key < 4096180251178 then
                  3218
                else
                  2805
          else
            if key < 4098712448705 then
              if key < 4096234496309 then
                if key < 4096234496308 then
                  4192
                else
                  4192
              else
                if key < 4098090497888 then
                  4192
                else
                  2115
            else
              if key < 4102435690401 then
                if key < 4098971021369 then
                  721
                else
                  3372
              else
                if key < 4102621654432 then
                  3009
                else
                  165
      else
        if key < 4145156856527 then
          if key < 4129852682541 then
            if key < 4111199338885 then
              if key < 4106705263402 then
                if key < 4106339021516 then
                  2411
                else
                  939
              else
                if key < 4108170340411 then
                  3400
                else
                  550
            else
              if key < 4126654066208 then
                if key < 4112899253483 then
                  3326
                else
                  920
              else
                if key < 4126675954152 then
                  2040
                else
                  268
          else
            if key < 4140701593035 then
              if key < 4130987588085 then
                if key < 4130195915088 then
                  3855
                else
                  3718
              else
                if key < 4131697817352 then
                  2043
                else
                  4153
            else
              if key < 4145064301817 then
                if key < 4144754322383 then
                  750
                else
                  3581
              else
                if key < 4145156856526 then
                  1591
                else
                  4199
        else
          if key < 4148652950276 then
            if key < 4145156856546 then
              if key < 4145156856529 then
                if key < 4145156856528 then
                  4199
                else
                  4199
              else
                if key < 4145156856545 then
                  4199
                else
                  4199
            else
              if key < 4146368584795 then
                if key < 4145156856547 then
                  4199
                else
                  4199
              else
                if key < 4146824001164 then
                  2738
                else
                  3168
          else
            if key < 4148652950290 then
              if key < 4148652950278 then
                if key < 4148652950277 then
                  4202
                else
                  4202
              else
                if key < 4148652950279 then
                  4202
                else
                  4202
            else
              if key < 4148652950296 then
                if key < 4148652950295 then
                  4202
                else
                  4202
              else
                if key < 4148652950297 then
                  4202
                else
                  4202
    else
      if key < 4251923227565 then
        if key < 4222939916364 then
          if key < 4179556496445 then
            if key < 4170625729885 then
              if key < 4170147565417 then
                if key < 4170128052565 then
                  1115
                else
                  3672
              else
                if key < 4170147822115 then
                  238
                else
                  1964
            else
              if key < 4178655587983 then
                if key < 4171524091320 then
                  2743
                else
                  313
              else
                if key < 4179520873667 then
                  1749
                else
                  3518
          else
            if key < 4216822595479 then
              if key < 4215018036055 then
                if key < 4214132584236 then
                  446
                else
                  3066
              else
                if key < 4215369418270 then
                  1729
                else
                  1653
            else
              if key < 4220176475988 then
                if key < 4217938392103 then
                  2170
                else
                  2277
              else
                if key < 4222793733096 then
                  193
                else
                  1222
        else
          if key < 4243365654083 then
            if key < 4236342145822 then
              if key < 4223905628527 then
                if key < 4223365459235 then
                  2358
                else
                  2849
              else
                if key < 4223911891585 then
                  849
                else
                  2648
            else
              if key < 4238137083214 then
                if key < 4236980825528 then
                  540
                else
                  2374
              else
                if key < 4239303445895 then
                  2108
                else
                  1227
          else
            if key < 4247769704152 then
              if key < 4244166160684 then
                if key < 4243704904889 then
                  551
                else
                  820
              else
                if key < 4245980739958 then
                  3808
                else
                  3776
            else
              if key < 4251427474653 then
                if key < 4251314080702 then
                  243
                else
                  2756
              else
                if key < 4251817048602 then
                  1952
                else
                  336
      else
        if key < 4254529481990 then
          if key < 4254529470578 then
            if key < 4253694575292 then
              if key < 4252214970384 then
                if key < 4252162865071 then
                  2634
                else
                  2499
              else
                if key < 4252774166616 then
                  1121
                else
                  1141
            else
              if key < 4254529469902 then
                if key < 4254529469809 then
                  3286
                else
                  4278
              else
                if key < 4254529470552 then
                  4273
                else
                  4271
          else
            if key < 4254529481491 then
              if key < 4254529471491 then
                if key < 4254529470771 then
                  4270
                else
                  4274
              else
                if key < 4254529478304 then
                  4282
                else
                  4267
            else
              if key < 4254529481832 then
                if key < 4254529481823 then
                  4269
                else
                  4281
              else
                if key < 4254529481922 then
                  4277
                else
                  4279
        else
          if key < 4260667165138 then
            if key < 4254529483096 then
              if key < 4254529483014 then
                if key < 4254529482307 then
                  4272
                else
                  4280
              else
                if key < 4254529483022 then
                  4276
                else
                  4268
            else
              if key < 4258157787694 then
                if key < 4254867361213 then
                  4283
                else
                  123
              else
                if key < 4258371005295 then
                  4130
                else
                  515
          else
            if key < 4265327527589 then
              if key < 4262750435426 then
                if key < 4261091587302 then
                  2103
                else
                  122
              else
                if key < 4263481232698 then
                  951
                else
                  327
            else
              if key < 4265826787360 then
                if key < 4265489017860 then
                  878
                else
                  2873
              else
                if key < 4279406134589 then
                  3296
                else
                  3645

private def bucket5 (key : Nat) : Nat :=
  if key < 4526542247571 then
    if key < 4439424435490 then
      if key < 4320746534007 then
        if key < 4299392224491 then
          if key < 4299392222105 then
            if key < 4297219088163 then
              if key < 4285494028709 then
                if key < 4284255944347 then
                  2575
                else
                  928
              else
                if key < 4288404527778 then
                  2419
                else
                  3834
            else
              if key < 4299370754803 then
                if key < 4298866164433 then
                  4106
                else
                  1136
              else
                if key < 4299392222086 then
                  3657
                else
                  4261
          else
            if key < 4299392222423 then
              if key < 4299392222240 then
                if key < 4299392222235 then
                  4256
                else
                  4254
              else
                if key < 4299392222279 then
                  4253
                else
                  4257
            else
              if key < 4299392224423 then
                if key < 4299392223785 then
                  4265
                else
                  4250
              else
                if key < 4299392224489 then
                  4252
                else
                  4264
        else
          if key < 4300797482597 then
            if key < 4299392224586 then
              if key < 4299392224509 then
                if key < 4299392224508 then
                  4260
                else
                  4258
              else
                if key < 4299392224523 then
                  4262
                else
                  4255
            else
              if key < 4299392224729 then
                if key < 4299392224727 then
                  4263
                else
                  4259
              else
                if key < 4299392224744 then
                  4251
                else
                  4266
          else
            if key < 4306478657263 then
              if key < 4301177172867 then
                if key < 4301048619726 then
                  605
                else
                  2230
              else
                if key < 4306410576739 then
                  2067
                else
                  769
            else
              if key < 4316193014471 then
                if key < 4308235241682 then
                  1070
                else
                  126
              else
                if key < 4320635457903 then
                  475
                else
                  749
      else
        if key < 4362580932258 then
          if key < 4338462236447 then
            if key < 4328827427792 then
              if key < 4323892842307 then
                if key < 4320843433808 then
                  4087
                else
                  1424
              else
                if key < 4326983738890 then
                  4009
                else
                  2320
            else
              if key < 4329383717771 then
                if key < 4329143899269 then
                  2224
                else
                  4010
              else
                if key < 4329975027788 then
                  3899
                else
                  3557
          else
            if key < 4354146820695 then
              if key < 4344668419044 then
                if key < 4340748180957 then
                  1326
                else
                  3713
              else
                if key < 4345297210489 then
                  2112
                else
                  423
            else
              if key < 4360610710392 then
                if key < 4359698117536 then
                  1453
                else
                  1801
              else
                if key < 4361707934011 then
                  2750
                else
                  3221
        else
          if key < 4409092508826 then
            if key < 4398588128602 then
              if key < 4397408372173 then
                if key < 4397029047790 then
                  880
                else
                  824
              else
                if key < 4398336118067 then
                  2282
                else
                  2646
            else
              if key < 4401289509026 then
                if key < 4398869462076 then
                  603
                else
                  1755
              else
                if key < 4405589107151 then
                  2580
                else
                  943
          else
            if key < 4432293581767 then
              if key < 4413250465292 then
                if key < 4411733760519 then
                  3115
                else
                  2758
              else
                if key < 4416226477614 then
                  1012
                else
                  1021
            else
              if key < 4434986467792 then
                if key < 4434432972296 then
                  2025
                else
                  3789
              else
                if key < 4438663407576 then
                  1548
                else
                  518
    else
      if key < 4476510885513 then
        if key < 4475173472105 then
          if key < 4457530329172 then
            if key < 4444451508322 then
              if key < 4442532752170 then
                if key < 4441023869914 then
                  3197
                else
                  1052
              else
                if key < 4443917404315 then
                  1908
                else
                  2960
            else
              if key < 4446805612233 then
                if key < 4444670962983 then
                  969
                else
                  636
              else
                if key < 4448886112276 then
                  2246
                else
                  2638
          else
            if key < 4459688628347 then
              if key < 4459002157410 then
                if key < 4458238051727 then
                  2141
                else
                  4151
              else
                if key < 4459578372240 then
                  3757
                else
                  424
            else
              if key < 4471976189326 then
                if key < 4471788022851 then
                  3506
                else
                  177
              else
                if key < 4475173472086 then
                  1899
                else
                  4261
        else
          if key < 4475173474491 then
            if key < 4475173472423 then
              if key < 4475173472240 then
                if key < 4475173472235 then
                  4256
                else
                  4254
              else
                if key < 4475173472279 then
                  4253
                else
                  4257
            else
              if key < 4475173474423 then
                if key < 4475173473785 then
                  4265
                else
                  4250
              else
                if key < 4475173474489 then
                  4252
                else
                  4264
          else
            if key < 4475173474586 then
              if key < 4475173474509 then
                if key < 4475173474508 then
                  4260
                else
                  4258
              else
                if key < 4475173474523 then
                  4262
                else
                  4255
            else
              if key < 4475173474744 then
                if key < 4475173474729 then
                  4263
                else
                  4251
              else
                if key < 4476182956798 then
                  4266
                else
                  2088
      else
        if key < 4512592251635 then
          if key < 4495474425446 then
            if key < 4483904709880 then
              if key < 4478868431916 then
                if key < 4477467348661 then
                  1912
                else
                  3430
              else
                if key < 4483755739720 then
                  469
                else
                  1764
            else
              if key < 4484734497980 then
                if key < 4483905212164 then
                  134
                else
                  2309
              else
                if key < 4491427527529 then
                  2929
                else
                  3006
          else
            if key < 4511544495069 then
              if key < 4506971466916 then
                if key < 4505697919772 then
                  1580
                else
                  3505
              else
                if key < 4511302413635 then
                  558
                else
                  3972
            else
              if key < 4512406847102 then
                if key < 4511644255083 then
                  904
                else
                  3278
              else
                if key < 4512564224317 then
                  2596
                else
                  1417
        else
          if key < 4514609981546 then
            if key < 4514609981528 then
              if key < 4514609981526 then
                if key < 4512796045923 then
                  882
                else
                  2795
              else
                if key < 4514609981527 then
                  4212
                else
                  4212
            else
              if key < 4514609981540 then
                if key < 4514609981529 then
                  4212
                else
                  4212
              else
                if key < 4514609981545 then
                  4212
                else
                  4212
          else
            if key < 4520120498930 then
              if key < 4517960848805 then
                if key < 4514609981547 then
                  4212
                else
                  4212
              else
                if key < 4519979821523 then
                  158
                else
                  323
            else
              if key < 4523118037170 then
                if key < 4520782001819 then
                  1010
                else
                  2049
              else
                if key < 4523821413455 then
                  2842
                else
                  2528
  else
    if key < 5430230635573 then
      if key < 5387962572764 then
        if key < 5376377559665 then
          if key < 4543096962066 then
            if key < 4529924681114 then
              if key < 4527971026764 then
                if key < 4527702854522 then
                  2261
                else
                  3250
              else
                if key < 4529367025255 then
                  2093
                else
                  680
            else
              if key < 4534136412322 then
                if key < 4532554504866 then
                  3195
                else
                  3781
              else
                if key < 4534518731663 then
                  3139
                else
                  3707
          else
            if key < 5376377559651 then
              if key < 4543905552632 then
                if key < 4543874657542 then
                  2569
                else
                  1182
              else
                if key < 5376085479135 then
                  3884
                else
                  467
            else
              if key < 5376377559653 then
                if key < 5376377559652 then
                  4208
                else
                  4208
              else
                if key < 5376377559654 then
                  4208
                else
                  4208
        else
          if key < 5387961081582 then
            if key < 5385574051771 then
              if key < 5376377559671 then
                if key < 5376377559670 then
                  4208
                else
                  4208
              else
                if key < 5376377559672 then
                  4208
                else
                  4208
            else
              if key < 5387669693011 then
                if key < 5387653381602 then
                  1775
                else
                  3837
              else
                if key < 5387961069970 then
                  2531
                else
                  4329
          else
            if key < 5387961280134 then
              if key < 5387961166053 then
                if key < 5387961162867 then
                  4324
                else
                  4322
              else
                if key < 5387961190191 then
                  4321
                else
                  4325
            else
              if key < 5387962530213 then
                if key < 5387962131777 then
                  4333
                else
                  4318
              else
                if key < 5387962571736 then
                  4320
                else
                  4332
      else
        if key < 5395120220226 then
          if key < 5388541162635 then
            if key < 5387962720548 then
              if key < 5387962584021 then
                if key < 5387962583661 then
                  4328
                else
                  4326
              else
                if key < 5387962632230 then
                  4330
                else
                  4331
            else
              if key < 5387962730835 then
                if key < 5387962721615 then
                  4327
                else
                  4319
              else
                if key < 5388297297569 then
                  4334
                else
                  1870
          else
            if key < 5395120220139 then
              if key < 5395120220133 then
                if key < 5391673084171 then
                  3600
                else
                  3222
              else
                if key < 5395120220134 then
                  4232
                else
                  4232
            else
              if key < 5395120220146 then
                if key < 5395120220141 then
                  4232
                else
                  4232
              else
                if key < 5395120220201 then
                  4232
                else
                  4232
        else
          if key < 5420926517423 then
            if key < 5395120220239 then
              if key < 5395120220230 then
                if key < 5395120220229 then
                  4232
                else
                  4232
              else
                if key < 5395120220233 then
                  4232
                else
                  4232
            else
              if key < 5412764107271 then
                if key < 5398092256797 then
                  4232
                else
                  2836
              else
                if key < 5413172299464 then
                  2464
                else
                  4029
          else
            if key < 5426438723860 then
              if key < 5421371450897 then
                if key < 5421270680771 then
                  564
                else
                  1644
              else
                if key < 5421723014727 then
                  3110
                else
                  1320
            else
              if key < 5426981213014 then
                if key < 5426595911322 then
                  1245
                else
                  4041
              else
                if key < 5429905685771 then
                  3410
                else
                  214
    else
      if key < 5504829732735 then
        if key < 5475416865860 then
          if key < 5466509621457 then
            if key < 5457077896679 then
              if key < 5443340924008 then
                if key < 5440962632235 then
                  2300
                else
                  1315
              else
                if key < 5449067602171 then
                  351
                else
                  3079
            else
              if key < 5459819861114 then
                if key < 5459393211821 then
                  1841
                else
                  2183
              else
                if key < 5464036979482 then
                  1023
                else
                  338
          else
            if key < 5472540597166 then
              if key < 5469318720479 then
                if key < 5469184211480 then
                  526
                else
                  261
              else
                if key < 5471451393608 then
                  170
                else
                  2131
            else
              if key < 5474210325148 then
                if key < 5472878577132 then
                  1743
                else
                  4095
              else
                if key < 5475396232384 then
                  2995
                else
                  1022
        else
          if key < 5502647865365 then
            if key < 5482926701133 then
              if key < 5480488736361 then
                if key < 5476883611619 then
                  335
                else
                  676
              else
                if key < 5480691834232 then
                  799
                else
                  3348
            else
              if key < 5486253577103 then
                if key < 5484224498154 then
                  1033
                else
                  286
              else
                if key < 5502455493028 then
                  634
                else
                  1181
          else
            if key < 5503069974332 then
              if key < 5502875150328 then
                if key < 5502719006790 then
                  1317
                else
                  1539
              else
                if key < 5503068271144 then
                  1265
                else
                  2199
            else
              if key < 5504205694758 then
                if key < 5503201977386 then
                  2242
                else
                  4173
              else
                if key < 5504673599491 then
                  630
                else
                  2975
      else
        if key < 5591203957647 then
          if key < 5521078740847 then
            if key < 5509510790244 then
              if key < 5507401201070 then
                if key < 5507381293977 then
                  905
                else
                  3638
              else
                if key < 5507437135527 then
                  2709
                else
                  279
            else
              if key < 5511929956010 then
                if key < 5509532397016 then
                  2815
                else
                  815
              else
                if key < 5512551002067 then
                  2541
                else
                  3623
          else
            if key < 5587965012888 then
              if key < 5587379020771 then
                if key < 5587013833234 then
                  1383
                else
                  3702
              else
                if key < 5587630590415 then
                  1886
                else
                  3341
            else
              if key < 5588795559790 then
                if key < 5588205197055 then
                  3745
                else
                  1062
              else
                if key < 5590546449579 then
                  3465
                else
                  2848
        else
          if key < 5611110477639 then
            if key < 5596474036815 then
              if key < 5591848845401 then
                if key < 5591758860089 then
                  1162
                else
                  2512
              else
                if key < 5591849977757 then
                  2073
                else
                  4083
            else
              if key < 5610238057903 then
                if key < 5598648083260 then
                  2939
                else
                  1785
              else
                if key < 5610445005059 then
                  864
                else
                  3315
          else
            if key < 5620694215257 then
              if key < 5617508566904 then
                if key < 5612592414522 then
                  3875
                else
                  627
              else
                if key < 5620492602927 then
                  246
                else
                  1501
            else
              if key < 5621712135734 then
                if key < 5621048598846 then
                  4091
                else
                  822
              else
                if key < 5624734987080 then
                  325
                else
                  1826

private def bucket6 (key : Nat) : Nat :=
  if key < 6014243781940 then
    if key < 5923318584184 then
      if key < 5861421747778 then
        if key < 5823527717104 then
          if key < 5811544223708 then
            if key < 5636800902559 then
              if key < 5636800902555 then
                if key < 5635769950698 then
                  1405
                else
                  2635
              else
                if key < 5636800902558 then
                  4184
                else
                  4184
            else
              if key < 5807144080334 then
                if key < 5806976791360 then
                  4184
                else
                  2768
              else
                if key < 5808549068573 then
                  1249
                else
                  1032
          else
            if key < 5820091341660 then
              if key < 5815531068271 then
                if key < 5811553777755 then
                  3979
                else
                  3864
              else
                if key < 5816379153301 then
                  1657
                else
                  3953
            else
              if key < 5821950948366 then
                if key < 5821880164448 then
                  1859
                else
                  1542
              else
                if key < 5822320970828 then
                  1936
                else
                  3890
        else
          if key < 5846457299417 then
            if key < 5834456723602 then
              if key < 5832974913492 then
                if key < 5831080736795 then
                  3731
                else
                  2766
              else
                if key < 5833669655570 then
                  3848
                else
                  970
            else
              if key < 5842399053358 then
                if key < 5841424436164 then
                  4161
                else
                  1724
              else
                if key < 5842399340834 then
                  2658
                else
                  228
          else
            if key < 5855987348514 then
              if key < 5848112472452 then
                if key < 5847579830113 then
                  1173
                else
                  427
              else
                if key < 5848239122078 then
                  789
                else
                  485
            else
              if key < 5856700829553 then
                if key < 5856515834238 then
                  3732
                else
                  2696
              else
                if key < 5861285752410 then
                  2824
                else
                  1372
      else
        if key < 5886690142110 then
          if key < 5865920150211 then
            if key < 5863612632266 then
              if key < 5862764723839 then
                if key < 5862213742851 then
                  3385
                else
                  2886
              else
                if key < 5863484050486 then
                  1251
                else
                  2894
            else
              if key < 5865090107146 then
                if key < 5864764517776 then
                  3878
                else
                  454
              else
                if key < 5865866057144 then
                  3857
                else
                  1603
          else
            if key < 5870736459116 then
              if key < 5866584116671 then
                if key < 5866006606915 then
                  1950
                else
                  3513
              else
                if key < 5869025669665 then
                  3437
                else
                  1648
            else
              if key < 5884651215917 then
                if key < 5884292739613 then
                  3283
                else
                  3829
              else
                if key < 5885580629886 then
                  3888
                else
                  1700
        else
          if key < 5923244987791 then
            if key < 5923123874011 then
              if key < 5923112261983 then
                if key < 5888089214170 then
                  2582
                else
                  2041
              else
                if key < 5923113713396 then
                  28
                else
                  23
            else
              if key < 5923127289555 then
                if key < 5923124272361 then
                  21
                else
                  20
              else
                if key < 5923138532401 then
                  24
                else
                  32
          else
            if key < 5923301473351 then
              if key < 5923299982679 then
                if key < 5923294792276 then
                  17
                else
                  19
              else
                if key < 5923300111204 then
                  31
                else
                  27
            else
              if key < 5923302581604 then
                if key < 5923301518336 then
                  25
                else
                  29
              else
                if key < 5923307544426 then
                  22
                else
                  30
    else
      if key < 5983340712139 then
        if key < 5957817991297 then
          if key < 5933293248819 then
            if key < 5927572048980 then
              if key < 5923319870069 then
                if key < 5923318717571 then
                  26
                else
                  18
              else
                if key < 5927376791163 then
                  33
                else
                  1385
            else
              if key < 5931302272922 then
                if key < 5927628240111 then
                  2020
                else
                  3904
              else
                if key < 5933196633863 then
                  3367
                else
                  3408
          else
            if key < 5940103342015 then
              if key < 5936850825255 then
                if key < 5933566646664 then
                  3068
                else
                  775
              else
                if key < 5937882550232 then
                  2850
                else
                  1894
            else
              if key < 5941533755889 then
                if key < 5940706195861 then
                  4002
                else
                  3528
              else
                if key < 5957566195888 then
                  2666
                else
                  1047
        else
          if key < 5966886293160 then
            if key < 5962869596190 then
              if key < 5960963236021 then
                if key < 5957986508391 then
                  701
                else
                  2690
              else
                if key < 5961143675516 then
                  2068
                else
                  415
            else
              if key < 5965000711460 then
                if key < 5962870655263 then
                  2468
                else
                  1324
              else
                if key < 5965140711797 then
                  2681
                else
                  1921
          else
            if key < 5977347377433 then
              if key < 5971101282902 then
                if key < 5970353641835 then
                  2838
                else
                  1629
              else
                if key < 5971840181578 then
                  1457
                else
                  1607
            else
              if key < 5983340708423 then
                if key < 5978714146286 then
                  1996
                else
                  1229
              else
                if key < 5983340708888 then
                  4295
                else
                  4290
      else
        if key < 5983969301695 then
          if key < 5983340768985 then
            if key < 5983340750896 then
              if key < 5983340713232 then
                if key < 5983340712267 then
                  4288
                else
                  4287
              else
                if key < 5983340716830 then
                  4291
                else
                  4299
            else
              if key < 5983340768535 then
                if key < 5983340766833 then
                  4284
                else
                  4286
              else
                if key < 5983340768971 then
                  4294
                else
                  4292
          else
            if key < 5983340774489 then
              if key < 5983340770914 then
                if key < 5983340769326 then
                  4296
                else
                  4289
              else
                if key < 5983340774446 then
                  4297
                else
                  4293
            else
              if key < 5983830928402 then
                if key < 5983340774858 then
                  4285
                else
                  4300
              else
                if key < 5983941142008 then
                  869
                else
                  217
        else
          if key < 6009720387244 then
            if key < 5997775633163 then
              if key < 5994455435432 then
                if key < 5986502179272 then
                  3667
                else
                  2195
              else
                if key < 5995623845040 then
                  1264
                else
                  3651
            else
              if key < 6003011980960 then
                if key < 6001627295894 then
                  3681
                else
                  400
              else
                if key < 6004900826203 then
                  2189
                else
                  3116
          else
            if key < 6013358916523 then
              if key < 6010104154308 then
                if key < 6009865553845 then
                  3440
                else
                  365
              else
                if key < 6010603775558 then
                  2948
                else
                  3466
            else
              if key < 6014009345922 then
                if key < 6013864181426 then
                  795
                else
                  2581
              else
                if key < 6014137634021 then
                  3965
                else
                  1553
  else
    if key < 6191482065985 then
      if key < 6059840580654 then
        if key < 6051421212770 then
          if key < 6032207648851 then
            if key < 6021815050492 then
              if key < 6015348014663 then
                if key < 6014681958458 then
                  2828
                else
                  1224
              else
                if key < 6016188616682 then
                  760
                else
                  1581
            else
              if key < 6031668540897 then
                if key < 6031264090766 then
                  800
                else
                  494
              else
                if key < 6031717467020 then
                  1716
                else
                  797
          else
            if key < 6044410473259 then
              if key < 6032850657640 then
                if key < 6032523287705 then
                  324
                else
                  431
              else
                if key < 6035699563470 then
                  1812
                else
                  4138
            else
              if key < 6047195400695 then
                if key < 6044568778829 then
                  409
                else
                  4022
              else
                if key < 6047812038605 then
                  582
                else
                  1475
        else
          if key < 6052891231546 then
            if key < 6052891231528 then
              if key < 6052891231526 then
                if key < 6052329819184 then
                  3677
                else
                  1379
              else
                if key < 6052891231527 then
                  4200
                else
                  4200
            else
              if key < 6052891231540 then
                if key < 6052891231529 then
                  4200
                else
                  4200
              else
                if key < 6052891231545 then
                  4200
                else
                  4200
          else
            if key < 6055746849507 then
              if key < 6055336235744 then
                if key < 6052891231547 then
                  4200
                else
                  4200
              else
                if key < 6055387641513 then
                  1705
                else
                  326
            else
              if key < 6056775746632 then
                if key < 6055804079044 then
                  4086
                else
                  3637
              else
                if key < 6058571048520 then
                  1900
                else
                  2305
      else
        if key < 6171055766910 then
          if key < 6155844021695 then
            if key < 6137259132136 then
              if key < 6069471755990 then
                if key < 6069429892710 then
                  2256
                else
                  1333
              else
                if key < 6070357180354 then
                  3310
                else
                  1157
            else
              if key < 6154998295402 then
                if key < 6147270174763 then
                  2226
                else
                  119
              else
                if key < 6155218385566 then
                  478
                else
                  1118
          else
            if key < 6162608539904 then
              if key < 6157599917357 then
                if key < 6157504621278 then
                  1447
                else
                  2010
              else
                if key < 6160941533989 then
                  868
                else
                  3736
            else
              if key < 6168269172596 then
                if key < 6166903247444 then
                  1816
                else
                  1042
              else
                if key < 6170071222401 then
                  705
                else
                  1920
        else
          if key < 6186307076660 then
            if key < 6176360463516 then
              if key < 6174895559153 then
                if key < 6171055823304 then
                  404
                else
                  379
              else
                if key < 6175889581777 then
                  3737
                else
                  3536
            else
              if key < 6183820494490 then
                if key < 6183327901279 then
                  3375
                else
                  1308
              else
                if key < 6184721025333 then
                  1811
                else
                  3779
          else
            if key < 6190725629507 then
              if key < 6189535338491 then
                if key < 6188446459886 then
                  3960
                else
                  2353
              else
                if key < 6190130402736 then
                  3439
                else
                  2267
            else
              if key < 6191482065836 then
                if key < 6191194895038 then
                  1096
                else
                  2310
              else
                if key < 6191482065855 then
                  4261
                else
                  4256
    else
      if key < 6222388853545 then
        if key < 6204694261161 then
          if key < 6191482068258 then
            if key < 6191482067535 then
              if key < 6191482066029 then
                if key < 6191482065990 then
                  4254
                else
                  4253
              else
                if key < 6191482066173 then
                  4257
                else
                  4265
            else
              if key < 6191482068239 then
                if key < 6191482068173 then
                  4250
                else
                  4252
              else
                if key < 6191482068241 then
                  4264
                else
                  4260
          else
            if key < 6191482068479 then
              if key < 6191482068336 then
                if key < 6191482068273 then
                  4258
                else
                  4255
              else
                if key < 6191482068477 then
                  4263
                else
                  4259
            else
              if key < 6204087240819 then
                if key < 6191482068494 then
                  4251
                else
                  4266
              else
                if key < 6204664800388 then
                  4116
                else
                  3613
        else
          if key < 6208702490986 then
            if key < 6206407451017 then
              if key < 6205484697886 then
                if key < 6205050653263 then
                  1513
                else
                  1398
              else
                if key < 6206185961954 then
                  3499
                else
                  1425
            else
              if key < 6208384403617 then
                if key < 6206712047845 then
                  2439
                else
                  4145
              else
                if key < 6208402486772 then
                  2988
                else
                  2677
          else
            if key < 6212984513778 then
              if key < 6212211259948 then
                if key < 6211024791948 then
                  3421
                else
                  1616
              else
                if key < 6212928169796 then
                  1472
                else
                  2329
            else
              if key < 6221578587860 then
                if key < 6221507114285 then
                  740
                else
                  1043
              else
                if key < 6222311395923 then
                  840
                else
                  3984
      else
        if key < 6265580513823 then
          if key < 6237417618978 then
            if key < 6229643240190 then
              if key < 6227614936141 then
                if key < 6226923107288 then
                  1221
                else
                  1664
              else
                if key < 6229317060290 then
                  3785
                else
                  3103
            else
              if key < 6237272291580 then
                if key < 6237147693558 then
                  3635
                else
                  3118
              else
                if key < 6237409791073 then
                  3923
                else
                  536
          else
            if key < 6243520729260 then
              if key < 6238933680080 then
                if key < 6238803493204 then
                  2702
                else
                  3743
              else
                if key < 6239802854492 then
                  1466
                else
                  3670
            else
              if key < 6265580495244 then
                if key < 6249256942603 then
                  896
                else
                  2882
              else
                if key < 6265580497566 then
                  4312
                else
                  4307
        else
          if key < 6265580797982 then
            if key < 6265580707605 then
              if key < 6265580519288 then
                if key < 6265580514460 then
                  4305
                else
                  4304
              else
                if key < 6265580537276 then
                  4308
                else
                  4316
            else
              if key < 6265580795597 then
                if key < 6265580787292 then
                  4301
                else
                  4303
              else
                if key < 6265580795802 then
                  4315
                else
                  4311
          else
            if key < 6265580825573 then
              if key < 6265580799755 then
                if key < 6265580798054 then
                  4309
                else
                  4313
              else
                if key < 6265580807696 then
                  4306
                else
                  4314
            else
              if key < 6265694644321 then
                if key < 6265580827417 then
                  4302
                else
                  4317
              else
                if key < 6267006577384 then
                  1196
                else
                  686

private def bucket7 (key : Nat) : Nat :=
  if key < 6506726735434 then
    if key < 6396086806801 then
      if key < 6323896920880 then
        if key < 6273696804276 then
          if key < 6273696803822 then
            if key < 6272188528819 then
              if key < 6268581787648 then
                if key < 6267439244915 then
                  1382
                else
                  2081
              else
                if key < 6268755128523 then
                  2006
                else
                  2009
            else
              if key < 6273696803792 then
                if key < 6272969310832 then
                  2136
                else
                  506
              else
                if key < 6273696803796 then
                  4241
                else
                  4241
          else
            if key < 6273696804132 then
              if key < 6273696803830 then
                if key < 6273696803823 then
                  4241
                else
                  4241
              else
                if key < 6273696803859 then
                  4241
                else
                  4241
            else
              if key < 6273696804272 then
                if key < 6273696804259 then
                  4241
                else
                  4241
              else
                if key < 6273696804273 then
                  4241
                else
                  4241
        else
          if key < 6281816838166 then
            if key < 6273696804323 then
              if key < 6273696804292 then
                if key < 6273696804279 then
                  4241
                else
                  4241
              else
                if key < 6273696804320 then
                  4241
                else
                  4241
            else
              if key < 6279567205361 then
                if key < 6273850465211 then
                  4241
                else
                  481
              else
                if key < 6280892943891 then
                  2546
                else
                  3755
          else
            if key < 6284346905072 then
              if key < 6281875711296 then
                if key < 6281845147069 then
                  2107
                else
                  4117
              else
                if key < 6284314817860 then
                  3723
                else
                  289
            else
              if key < 6321249261960 then
                if key < 6285239503482 then
                  2015
                else
                  2535
              else
                if key < 6322373680744 then
                  317
                else
                  2097
      else
        if key < 6381440798973 then
          if key < 6340858290866 then
            if key < 6336393662934 then
              if key < 6327163783305 then
                if key < 6327137482983 then
                  781
                else
                  2814
              else
                if key < 6327925147316 then
                  1128
                else
                  830
            else
              if key < 6337445189883 then
                if key < 6336893893944 then
                  1902
                else
                  4127
              else
                if key < 6340620754604 then
                  451
                else
                  3870
          else
            if key < 6344085376277 then
              if key < 6342874397067 then
                if key < 6342030408847 then
                  741
                else
                  2434
              else
                if key < 6344049981660 then
                  3633
                else
                  761
            else
              if key < 6345608817767 then
                if key < 6345572473510 then
                  2794
                else
                  3643
              else
                if key < 6380765514913 then
                  1345
                else
                  1100
        else
          if key < 6388155913714 then
            if key < 6387114037069 then
              if key < 6385349403321 then
                if key < 6384963213171 then
                  2116
                else
                  483
              else
                if key < 6385444027577 then
                  2861
                else
                  1114
            else
              if key < 6387884982934 then
                if key < 6387191060046 then
                  3273
                else
                  2567
              else
                if key < 6388075342460 then
                  3242
                else
                  2285
          else
            if key < 6394333177948 then
              if key < 6392112943889 then
                if key < 6391766084151 then
                  3675
                else
                  2139
              else
                if key < 6394319502729 then
                  2379
                else
                  1322
            else
              if key < 6395172806110 then
                if key < 6395057973602 then
                  3605
                else
                  4163
              else
                if key < 6395484971329 then
                  4050
                else
                  3561
    else
      if key < 6434901498322 then
        if key < 6418168715984 then
          if key < 6418168427901 then
            if key < 6418168388191 then
              if key < 6399747955895 then
                if key < 6397446623517 then
                  3470
                else
                  2973
              else
                if key < 6418168385869 then
                  2194
                else
                  4312
            else
              if key < 6418168405085 then
                if key < 6418168404448 then
                  4307
                else
                  4305
              else
                if key < 6418168409913 then
                  4304
                else
                  4308
          else
            if key < 6418168688607 then
              if key < 6418168686222 then
                if key < 6418168598230 then
                  4316
                else
                  4301
              else
                if key < 6418168686427 then
                  4315
                else
                  4311
            else
              if key < 6418168690380 then
                if key < 6418168688679 then
                  4309
                else
                  4313
              else
                if key < 6418168698321 then
                  4306
                else
                  4314
        else
          if key < 6425628997582 then
            if key < 6419756880972 then
              if key < 6418168718042 then
                if key < 6418168716198 then
                  4310
                else
                  4302
              else
                if key < 6418830436480 then
                  4317
                else
                  4059
            else
              if key < 6422929020691 then
                if key < 6420180969671 then
                  1189
                else
                  1588
              else
                if key < 6424956801727 then
                  3558
                else
                  4160
          else
            if key < 6429176585403 then
              if key < 6428011631951 then
                if key < 6426548098573 then
                  237
                else
                  1820
              else
                if key < 6428988100980 then
                  3407
                else
                  4060
            else
              if key < 6432328010576 then
                if key < 6429917630886 then
                  2308
                else
                  1566
              else
                if key < 6432757173547 then
                  2936
                else
                  1963
      else
        if key < 6464583648796 then
          if key < 6456562935386 then
            if key < 6451797784630 then
              if key < 6441004539727 then
                if key < 6435333800267 then
                  542
                else
                  529
              else
                if key < 6451792633302 then
                  3790
                else
                  3786
            else
              if key < 6452494741176 then
                if key < 6452485088851 then
                  1819
                else
                  2944
              else
                if key < 6456380555654 then
                  284
                else
                  364
          else
            if key < 6458331811476 then
              if key < 6457170130895 then
                if key < 6456804507322 then
                  166
                else
                  1502
              else
                if key < 6458324104176 then
                  2205
                else
                  4065
            else
              if key < 6462845070766 then
                if key < 6459796653559 then
                  1347
                else
                  3624
              else
                if key < 6463969986172 then
                  1169
                else
                  462
        else
          if key < 6467734981545 then
            if key < 6467734981527 then
              if key < 6467637340259 then
                if key < 6465486189585 then
                  736
                else
                  3805
              else
                if key < 6467734981526 then
                  1163
                else
                  4205
            else
              if key < 6467734981529 then
                if key < 6467734981528 then
                  4205
                else
                  4205
              else
                if key < 6467734981540 then
                  4205
                else
                  4205
          else
            if key < 6503682104920 then
              if key < 6467734981547 then
                if key < 6467734981546 then
                  4205
                else
                  4205
              else
                if key < 6468304017729 then
                  4205
                else
                  164
            else
              if key < 6504610689926 then
                if key < 6504178334101 then
                  2969
                else
                  2654
              else
                if key < 6506707445826 then
                  2823
                else
                  223
  else
    if key < 6784317212133 then
      if key < 6544117651307 then
        if key < 6510171651442 then
          if key < 6506726747448 then
            if key < 6506726736396 then
              if key < 6506726736177 then
                if key < 6506726735527 then
                  4278
                else
                  4273
              else
                if key < 6506726736203 then
                  4271
                else
                  4270
            else
              if key < 6506726743929 then
                if key < 6506726737116 then
                  4274
                else
                  4282
              else
                if key < 6506726747116 then
                  4267
                else
                  4269
          else
            if key < 6506726747615 then
              if key < 6506726747544 then
                if key < 6506726747457 then
                  4281
                else
                  4277
              else
                if key < 6506726747547 then
                  4275
                else
                  4279
            else
              if key < 6506726748639 then
                if key < 6506726747932 then
                  4272
                else
                  4280
              else
                if key < 6506726748721 then
                  4276
                else
                  4283
        else
          if key < 6527386256954 then
            if key < 6525770727713 then
              if key < 6510530823161 then
                if key < 6510211569809 then
                  1445
                else
                  3567
              else
                if key < 6525410824555 then
                  2240
                else
                  1284
            else
              if key < 6526419073207 then
                if key < 6525968998163 then
                  1985
                else
                  4107
              else
                if key < 6527269397540 then
                  1454
                else
                  2038
          else
            if key < 6542537202107 then
              if key < 6533257065897 then
                if key < 6528960513198 then
                  367
                else
                  640
              else
                if key < 6541049586959 then
                  2947
                else
                  1498
            else
              if key < 6543686245595 then
                if key < 6543423677221 then
                  1906
                else
                  3886
              else
                if key < 6544019809669 then
                  2406
                else
                  1740
      else
        if key < 6740304409577 then
          if key < 6721085818308 then
            if key < 6547049638490 then
              if key < 6544893186538 then
                if key < 6544389877638 then
                  510
                else
                  967
              else
                if key < 6547011025988 then
                  2496
                else
                  3900
            else
              if key < 6552315067076 then
                if key < 6550518704184 then
                  3784
                else
                  925
              else
                if key < 6720970266596 then
                  3481
                else
                  3129
          else
            if key < 6730451997364 then
              if key < 6728120405366 then
                if key < 6727450473944 then
                  3210
                else
                  520
              else
                if key < 6728378239615 then
                  3520
                else
                  2752
            else
              if key < 6735640979013 then
                if key < 6731417221210 then
                  3257
                else
                  1550
              else
                if key < 6737523075957 then
                  1082
                else
                  2420
        else
          if key < 6760536544744 then
            if key < 6747028442352 then
              if key < 6746636478540 then
                if key < 6741547150704 then
                  2012
                else
                  898
              else
                if key < 6746720829607 then
                  3167
                else
                  3349
            else
              if key < 6749737233417 then
                if key < 6748624534852 then
                  4148
                else
                  2061
              else
                if key < 6758807256035 then
                  1713
                else
                  195
          else
            if key < 6769254526008 then
              if key < 6763357644113 then
                if key < 6760799860433 then
                  919
                else
                  3386
              else
                if key < 6769208064573 then
                  3909
                else
                  1220
            else
              if key < 6776314583898 then
                if key < 6776224487051 then
                  1209
                else
                  4068
              else
                if key < 6776800360477 then
                  927
                else
                  3282
    else
      if key < 6823442726036 then
        if key < 6818006032402 then
          if key < 6808334642603 then
            if key < 6796073114142 then
              if key < 6794053889266 then
                if key < 6784554381010 then
                  3761
                else
                  363
              else
                if key < 6795725871388 then
                  3160
                else
                  2393
            else
              if key < 6807572920404 then
                if key < 6800406066196 then
                  1638
                else
                  661
              else
                if key < 6808061299636 then
                  3435
                else
                  2384
          else
            if key < 6814752681736 then
              if key < 6814040193383 then
                if key < 6811170532277 then
                  3237
                else
                  1898
              else
                if key < 6814413599633 then
                  2463
                else
                  754
            else
              if key < 6815753240441 then
                if key < 6815350173796 then
                  3780
                else
                  2371
              else
                if key < 6818006032309 then
                  3997
                else
                  4278
        else
          if key < 6818006044332 then
            if key < 6818006033991 then
              if key < 6818006033078 then
                if key < 6818006033052 then
                  4273
                else
                  4271
              else
                if key < 6818006033271 then
                  4270
                else
                  4274
            else
              if key < 6818006043991 then
                if key < 6818006040804 then
                  4282
                else
                  4267
              else
                if key < 6818006044323 then
                  4269
                else
                  4281
          else
            if key < 6818006044807 then
              if key < 6818006044422 then
                if key < 6818006044419 then
                  4277
                else
                  4275
              else
                if key < 6818006044490 then
                  4279
                else
                  4272
            else
              if key < 6818006045522 then
                if key < 6818006045514 then
                  4280
                else
                  4276
              else
                if key < 6819683448516 then
                  4268
                else
                  1735
      else
        if key < 6925702369914 then
          if key < 6914494284734 then
            if key < 6909822490264 then
              if key < 6900540415446 then
                if key < 6900178033471 then
                  2576
                else
                  1602
              else
                if key < 6901020161788 then
                  2052
                else
                  698
            else
              if key < 6911419018948 then
                if key < 6911160719701 then
                  513
                else
                  1011
              else
                if key < 6913383130980 then
                  1450
                else
                  3462
          else
            if key < 6923256286447 then
              if key < 6917609634146 then
                if key < 6915921701335 then
                  3065
                else
                  1257
              else
                if key < 6918831475232 then
                  1271
                else
                  3733
            else
              if key < 6923417313571 then
                if key < 6923309875727 then
                  2573
                else
                  280
              else
                if key < 6925465257401 then
                  1260
                else
                  121
        else
          if key < 6933320919046 then
            if key < 6933320919028 then
              if key < 6933320919026 then
                if key < 6931247247835 then
                  3038
                else
                  1134
              else
                if key < 6933320919027 then
                  4210
                else
                  4210
            else
              if key < 6933320919040 then
                if key < 6933320919029 then
                  4210
                else
                  4210
              else
                if key < 6933320919045 then
                  4210
                else
                  4210
          else
            if key < 6946588256547 then
              if key < 6938307514151 then
                if key < 6933320919047 then
                  4210
                else
                  4210
              else
                if key < 6946254092096 then
                  3318
                else
                  3893
            else
              if key < 6948129349333 then
                if key < 6947859126213 then
                  2111
                else
                  2851
              else
                if key < 6948440946485 then
                  2150
                else
                  1397

private def bucket8 (key : Nat) : Nat :=
  if key < 7199636944894 then
    if key < 7038430767076 then
      if key < 7027785427917 then
        if key < 6986609614954 then
          if key < 6971202997169 then
            if key < 6955101331521 then
              if key < 6953215074555 then
                if key < 6952652613028 then
                  1493
                else
                  3285
              else
                if key < 6953219880663 then
                  2720
                else
                  3241
            else
              if key < 6968910276809 then
                if key < 6963535990821 then
                  2517
                else
                  614
              else
                if key < 6970486966836 then
                  2395
                else
                  2532
          else
            if key < 6983526977427 then
              if key < 6982703309135 then
                if key < 6973968001204 then
                  3114
                else
                  889
              else
                if key < 6983454873884 then
                  2180
                else
                  2996
            else
              if key < 6985793791367 then
                if key < 6984949309669 then
                  2864
                else
                  3010
              else
                if key < 6986530318327 then
                  2957
                else
                  787
        else
          if key < 7007511099098 then
            if key < 7002951084569 then
              if key < 6997879722304 then
                if key < 6986776153858 then
                  1677
                else
                  3192
              else
                if key < 6997910776316 then
                  1105
                else
                  1535
            else
              if key < 7006017489703 then
                if key < 7005821806615 then
                  4125
                else
                  2510
              else
                if key < 7006565307922 then
                  2433
                else
                  133
          else
            if key < 7011810674291 then
              if key < 7008146597080 then
                if key < 7008128454321 then
                  419
                else
                  3196
              else
                if key < 7008573507319 then
                  3986
                else
                  129
            else
              if key < 7011935184738 then
                if key < 7011833685577 then
                  856
                else
                  1577
              else
                if key < 7012439592691 then
                  2313
                else
                  3593
      else
        if key < 7028520260821 then
          if key < 7028519990401 then
            if key < 7028519950691 then
              if key < 7028399096478 then
                if key < 7027848091913 then
                  270
                else
                  4105
              else
                if key < 7028519948369 then
                  359
                else
                  4312
            else
              if key < 7028519967585 then
                if key < 7028519966948 then
                  4307
                else
                  4305
              else
                if key < 7028519972413 then
                  4304
                else
                  4308
          else
            if key < 7028520248927 then
              if key < 7028520240417 then
                if key < 7028520160730 then
                  4316
                else
                  4301
              else
                if key < 7028520248722 then
                  4303
                else
                  4315
            else
              if key < 7028520251179 then
                if key < 7028520251107 then
                  4311
                else
                  4309
              else
                if key < 7028520252880 then
                  4313
                else
                  4306
        else
          if key < 7036189704288 then
            if key < 7029857060359 then
              if key < 7028520278698 then
                if key < 7028520278484 then
                  4314
                else
                  4310
              else
                if key < 7028520280542 then
                  4302
                else
                  4317
            else
              if key < 7030781891741 then
                if key < 7030559944302 then
                  127
                else
                  131
              else
                if key < 7035262137164 then
                  516
                else
                  159
          else
            if key < 7038430767009 then
              if key < 7037074638839 then
                if key < 7036602861136 then
                  517
                else
                  3252
              else
                if key < 7038430767008 then
                  2839
                else
                  4226
            else
              if key < 7038430767016 then
                if key < 7038430767014 then
                  4226
                else
                  4226
              else
                if key < 7038430767021 then
                  4226
                else
                  4226
    else
      if key < 7113131208022 then
        if key < 7086957118207 then
          if key < 7045844458044 then
            if key < 7038430767108 then
              if key < 7038430767104 then
                if key < 7038430767101 then
                  4226
                else
                  4226
              else
                if key < 7038430767105 then
                  4226
                else
                  4226
            else
              if key < 7045515513545 then
                if key < 7038430767114 then
                  4226
                else
                  4226
              else
                if key < 7045811286611 then
                  1878
                else
                  2275
          else
            if key < 7084830806597 then
              if key < 7048210064426 then
                if key < 7047173512077 then
                  2895
                else
                  124
              else
                if key < 7082981970103 then
                  1148
                else
                  3995
            else
              if key < 7086750329884 then
                if key < 7085370221210 then
                  2149
                else
                  4061
              else
                if key < 7086932276365 then
                  3604
                else
                  2507
        else
          if key < 7103970380134 then
            if key < 7099347916958 then
              if key < 7090006900516 then
                if key < 7089960301741 then
                  3589
                else
                  3307
              else
                if key < 7091885876152 then
                  3431
                else
                  2601
            else
              if key < 7100379577023 then
                if key < 7100151040259 then
                  3856
                else
                  2624
              else
                if key < 7100911948036 then
                  755
                else
                  3351
          else
            if key < 7106843893614 then
              if key < 7104969904335 then
                if key < 7104083325959 then
                  1860
                else
                  3494
              else
                if key < 7105915165295 then
                  1290
                else
                  2161
            else
              if key < 7108237829278 then
                if key < 7106849700278 then
                  3406
                else
                  331
              else
                if key < 7109233948364 then
                  3988
                else
                  3276
      else
        if key < 7181247026021 then
          if key < 7124717595540 then
            if key < 7116007217853 then
              if key < 7114791177595 then
                if key < 7113992936520 then
                  1008
                else
                  2319
              else
                if key < 7115347533961 then
                  2643
                else
                  3950
            else
              if key < 7121869054257 then
                if key < 7120279430835 then
                  3709
                else
                  1311
              else
                if key < 7122274476978 then
                  2827
                else
                  3527
          else
            if key < 7178265049110 then
              if key < 7128156566209 then
                if key < 7127785360760 then
                  132
                else
                  2913
              else
                if key < 7178238623667 then
                  1872
                else
                  3787
            else
              if key < 7178873326971 then
                if key < 7178766184770 then
                  2670
                else
                  356
              else
                if key < 7180977138472 then
                  2193
                else
                  1656
        else
          if key < 7190468131017 then
            if key < 7187702192297 then
              if key < 7182396264558 then
                if key < 7181585270757 then
                  2880
                else
                  975
              else
                if key < 7186118900726 then
                  2684
                else
                  1787
            else
              if key < 7189261286070 then
                if key < 7189189915107 then
                  2475
                else
                  734
              else
                if key < 7189510615272 then
                  3608
                else
                  2887
          else
            if key < 7196334446445 then
              if key < 7193170259861 then
                if key < 7191677866641 then
                  1652
                else
                  1160
              else
                if key < 7193460619411 then
                  1017
                else
                  3043
            else
              if key < 7198109720192 then
                if key < 7196885381596 then
                  2426
                else
                  590
              else
                if key < 7198916477617 then
                  199
                else
                  3108
  else
    if key < 7317397976198 then
      if key < 7290205538461 then
        if key < 7270438823720 then
          if key < 7225607086913 then
            if key < 7214932972233 then
              if key < 7205938095597 then
                if key < 7200065205588 then
                  1439
                else
                  2837
              else
                if key < 7206261478797 then
                  3783
                else
                  2173
            else
              if key < 7222367102645 then
                if key < 7222247959238 then
                  2413
                else
                  2763
              else
                if key < 7223990004867 then
                  2383
                else
                  2445
          else
            if key < 7265062229416 then
              if key < 7227016909666 then
                if key < 7226097536515 then
                  4097
                else
                  3186
              else
                if key < 7227400483352 then
                  2522
                else
                  3063
            else
              if key < 7268206667441 then
                if key < 7266022195901 then
                  3198
                else
                  1323
              else
                if key < 7270096943244 then
                  3580
                else
                  1356
        else
          if key < 7277305294040 then
            if key < 7277305294026 then
              if key < 7274456418571 then
                if key < 7271998811014 then
                  3639
                else
                  2747
              else
                if key < 7276775259796 then
                  1810
                else
                  2235
            else
              if key < 7277305294028 then
                if key < 7277305294027 then
                  4213
                else
                  4213
              else
                if key < 7277305294029 then
                  4213
                else
                  4213
          else
            if key < 7280506893165 then
              if key < 7277305294046 then
                if key < 7277305294045 then
                  4213
                else
                  4213
              else
                if key < 7277305294047 then
                  4213
                else
                  4213
            else
              if key < 7288558715058 then
                if key < 7288558715055 then
                  1344
                else
                  4197
              else
                if key < 7288558715059 then
                  4197
                else
                  4197
      else
        if key < 7315475361809 then
          if key < 7299297993457 then
            if key < 7295621692609 then
              if key < 7291429527757 then
                if key < 7291043897285 then
                  1410
                else
                  973
              else
                if key < 7295123225444 then
                  4084
                else
                  2875
            else
              if key < 7297213821289 then
                if key < 7296886552757 then
                  315
                else
                  2659
              else
                if key < 7299233658230 then
                  128
                else
                  3595
          else
            if key < 7312417662711 then
              if key < 7300203254855 then
                if key < 7300199944433 then
                  120
                else
                  3434
              else
                if key < 7303971300573 then
                  3683
                else
                  3991
            else
              if key < 7314279545027 then
                if key < 7313062720047 then
                  3531
                else
                  1538
              else
                if key < 7314653090951 then
                  3504
                else
                  2489
        else
          if key < 7317397976007 then
            if key < 7317397975671 then
              if key < 7317305771505 then
                if key < 7315529651319 then
                  2538
                else
                  405
              else
                if key < 7317397975667 then
                  135
                else
                  4237
            else
              if key < 7317397975705 then
                if key < 7317397975698 then
                  4237
                else
                  4237
              else
                if key < 7317397975734 then
                  4237
                else
                  4237
          else
            if key < 7317397976151 then
              if key < 7317397976147 then
                if key < 7317397976134 then
                  4237
                else
                  4237
              else
                if key < 7317397976148 then
                  4237
                else
                  4237
            else
              if key < 7317397976167 then
                if key < 7317397976154 then
                  4237
                else
                  4237
              else
                if key < 7317397976195 then
                  4237
                else
                  4237
    else
      if key < 7380446909923 then
        if key < 7356961176961 then
          if key < 7344509948183 then
            if key < 7336826869670 then
              if key < 7334439365972 then
                if key < 7331437221192 then
                  4237
                else
                  836
              else
                if key < 7335060853334 then
                  3174
                else
                  859
            else
              if key < 7340250810663 then
                if key < 7338363949488 then
                  584
                else
                  1815
              else
                if key < 7341988024639 then
                  1452
                else
                  2219
          else
            if key < 7348274962930 then
              if key < 7347817638569 then
                if key < 7345963313638 then
                  3354
                else
                  1873
              else
                if key < 7347991550548 then
                  1800
                else
                  2708
            else
              if key < 7351187127445 then
                if key < 7349081608633 then
                  3007
                else
                  3491
              else
                if key < 7351456856455 then
                  2554
                else
                  1127
        else
          if key < 7374115931548 then
            if key < 7367227433833 then
              if key < 7357048004926 then
                if key < 7356985219461 then
                  3200
                else
                  185
              else
                if key < 7359677098654 then
                  2360
                else
                  1974
            else
              if key < 7368243309794 then
                if key < 7368241751202 then
                  416
                else
                  1214
              else
                if key < 7371879279567 then
                  2191
                else
                  996
          else
            if key < 7380446909586 then
              if key < 7376272409566 then
                if key < 7375697961986 then
                  3067
                else
                  491
              else
                if key < 7379844470596 then
                  172
                else
                  2669
            else
              if key < 7380446909740 then
                if key < 7380446909735 then
                  4261
                else
                  4254
              else
                if key < 7380446909779 then
                  4253
                else
                  4257
      else
        if key < 7390481548258 then
          if key < 7380446912086 then
            if key < 7380446911991 then
              if key < 7380446911923 then
                if key < 7380446911285 then
                  4265
                else
                  4250
              else
                if key < 7380446911989 then
                  4252
                else
                  4264
            else
              if key < 7380446912009 then
                if key < 7380446912008 then
                  4260
                else
                  4258
              else
                if key < 7380446912023 then
                  4262
                else
                  4255
          else
            if key < 7381051416607 then
              if key < 7380446912229 then
                if key < 7380446912227 then
                  4263
                else
                  4259
              else
                if key < 7380446912244 then
                  4251
                else
                  4266
            else
              if key < 7388541331548 then
                if key < 7386614363041 then
                  3443
                else
                  1867
              else
                if key < 7389908483365 then
                  1528
                else
                  604
        else
          if key < 7390481548355 then
            if key < 7390481548271 then
              if key < 7390481548264 then
                if key < 7390481548259 then
                  4221
                else
                  4221
              else
                if key < 7390481548266 then
                  4221
                else
                  4221
            else
              if key < 7390481548351 then
                if key < 7390481548326 then
                  4221
                else
                  4221
              else
                if key < 7390481548354 then
                  4221
                else
                  4221
          else
            if key < 7394800924319 then
              if key < 7390481548364 then
                if key < 7390481548358 then
                  4221
                else
                  4221
              else
                if key < 7390858529014 then
                  4221
                else
                  2062
            else
              if key < 7396926900958 then
                if key < 7395538724861 then
                  2770
                else
                  3339
              else
                if key < 7397052491740 then
                  247
                else
                  2999

private def bucket9 (key : Nat) : Nat :=
  if key < 7908735610347 then
    if key < 7810456221152 then
      if key < 7794588638551 then
        if key < 7414381665082 then
          if key < 7405618267108 then
            if key < 7405618267021 then
              if key < 7405618267014 then
                if key < 7405618267009 then
                  4218
                else
                  4218
              else
                if key < 7405618267016 then
                  4218
                else
                  4218
            else
              if key < 7405618267104 then
                if key < 7405618267076 then
                  4218
                else
                  4218
              else
                if key < 7405618267105 then
                  4218
                else
                  4218
          else
            if key < 7410440025730 then
              if key < 7405808272384 then
                if key < 7405618267114 then
                  4218
                else
                  4218
              else
                if key < 7405911473722 then
                  2228
                else
                  3089
            else
              if key < 7412551831520 then
                if key < 7410492372946 then
                  3913
                else
                  1668
              else
                if key < 7414338913010 then
                  3360
                else
                  3826
        else
          if key < 7459807764476 then
            if key < 7455978349026 then
              if key < 7453453010257 then
                if key < 7451576434952 then
                  1253
                else
                  215
              else
                if key < 7455049696471 then
                  3362
                else
                  954
            else
              if key < 7459158340964 then
                if key < 7458901080959 then
                  3569
                else
                  728
              else
                if key < 7459505147904 then
                  3070
                else
                  3517
          else
            if key < 7462298740964 then
              if key < 7460431196278 then
                if key < 7459865503713 then
                  3287
                else
                  3560
              else
                if key < 7460708731921 then
                  497
                else
                  2980
            else
              if key < 7463663634961 then
                if key < 7463214500883 then
                  2917
                else
                  2984
              else
                if key < 7464325555290 then
                  2536
                else
                  1392
      else
        if key < 7806941067553 then
          if key < 7799471460352 then
            if key < 7798920014578 then
              if key < 7795249274641 then
                if key < 7794662443944 then
                  3821
                else
                  4119
              else
                if key < 7797959834619 then
                  2704
                else
                  3032
            else
              if key < 7799451630236 then
                if key < 7799233760848 then
                  2074
                else
                  3742
              else
                if key < 7799467213194 then
                  1918
                else
                  302
          else
            if key < 7803818959665 then
              if key < 7801653677540 then
                if key < 7799904548667 then
                  2600
                else
                  917
              else
                if key < 7802560287220 then
                  1036
                else
                  3976
            else
              if key < 7805618095536 then
                if key < 7803897768540 then
                  2716
                else
                  846
              else
                if key < 7805924549861 then
                  909
                else
                  978
        else
          if key < 7808401470201 then
            if key < 7808401470134 then
              if key < 7807777666139 then
                if key < 7807172591582 then
                  484
                else
                  935
              else
                if key < 7808401470133 then
                  390
                else
                  4225
            else
              if key < 7808401470141 then
                if key < 7808401470139 then
                  4225
                else
                  4225
              else
                if key < 7808401470146 then
                  4225
                else
                  4225
          else
            if key < 7808401470233 then
              if key < 7808401470229 then
                if key < 7808401470226 then
                  4225
                else
                  4225
              else
                if key < 7808401470230 then
                  4225
                else
                  4225
            else
              if key < 7809213508267 then
                if key < 7808401470239 then
                  4225
                else
                  4225
              else
                if key < 7809673389926 then
                  1546
                else
                  524
    else
      if key < 7869954905086 then
        if key < 7866326530557 then
          if key < 7866319021729 then
            if key < 7854383930733 then
              if key < 7848469875714 then
                if key < 7810759987742 then
                  2227
                else
                  3105
              else
                if key < 7853064885653 then
                  642
                else
                  2478
            else
              if key < 7864780579886 then
                if key < 7863051508696 then
                  1792
                else
                  1690
              else
                if key < 7864862136934 then
                  3854
                else
                  2548
          else
            if key < 7866319622832 then
              if key < 7866319486210 then
                if key < 7866319079785 then
                  4346
                else
                  4341
              else
                if key < 7866319502144 then
                  4339
                else
                  4338
            else
              if key < 7866324330761 then
                if key < 7866320072546 then
                  4342
                else
                  4350
              else
                if key < 7866326322941 then
                  4335
                else
                  4337
        else
          if key < 7866327326052 then
            if key < 7866326634514 then
              if key < 7866326590184 then
                if key < 7866326535698 then
                  4349
                else
                  4345
              else
                if key < 7866326591983 then
                  4343
                else
                  4347
            else
              if key < 7866327274617 then
                if key < 7866326833027 then
                  4340
                else
                  4348
              else
                if key < 7866327279952 then
                  4344
                else
                  4336
          else
            if key < 7868238582566 then
              if key < 7867055881485 then
                if key < 7866646622166 then
                  4351
                else
                  3333
              else
                if key < 7868000159721 then
                  2632
                else
                  1887
            else
              if key < 7869219485051 then
                if key < 7868747768386 then
                  1423
                else
                  835
              else
                if key < 7869798697422 then
                  3617
                else
                  2914
      else
        if key < 7902114772542 then
          if key < 7885238003522 then
            if key < 7882511537142 then
              if key < 7878885422913 then
                if key < 7878254815821 then
                  3931
                else
                  1009
              else
                if key < 7880074794345 then
                  3889
                else
                  652
            else
              if key < 7884879092732 then
                if key < 7882870287007 then
                  796
                else
                  4093
              else
                if key < 7885201443494 then
                  3239
                else
                  4016
          else
            if key < 7890552951777 then
              if key < 7888100024860 then
                if key < 7887466236582 then
                  3436
                else
                  3752
              else
                if key < 7890451294178 then
                  1129
                else
                  1420
            else
              if key < 7898529660834 then
                if key < 7898233341913 then
                  606
                else
                  3095
              else
                if key < 7901237455815 then
                  2718
                else
                  1604
        else
          if key < 7902114773022 then
            if key < 7902114772580 then
              if key < 7902114772572 then
                if key < 7902114772546 then
                  4249
                else
                  4249
              else
                if key < 7902114772573 then
                  4249
                else
                  4249
            else
              if key < 7902114772882 then
                if key < 7902114772609 then
                  4249
                else
                  4249
              else
                if key < 7902114773009 then
                  4249
                else
                  4249
          else
            if key < 7902114773042 then
              if key < 7902114773026 then
                if key < 7902114773023 then
                  4249
                else
                  4249
              else
                if key < 7902114773029 then
                  4249
                else
                  4249
            else
              if key < 7906031399303 then
                if key < 7902114773070 then
                  4249
                else
                  4249
              else
                if key < 7907258061511 then
                  1223
                else
                  2077
  else
    if key < 8098905383964 then
      if key < 8031277026147 then
        if key < 7968592505832 then
          if key < 7923004563676 then
            if key < 7916633616788 then
              if key < 7913724044421 then
                if key < 7909719669422 then
                  2830
                else
                  3162
              else
                if key < 7914505945680 then
                  3954
                else
                  2879
            else
              if key < 7917269946513 then
                if key < 7916974955860 then
                  1622
                else
                  2853
              else
                if key < 7920372787992 then
                  556
                else
                  1776
          else
            if key < 7925013793183 then
              if key < 7923452805508 then
                if key < 7923233063795 then
                  1418
                else
                  1839
              else
                if key < 7925013793180 then
                  1093
                else
                  4187
            else
              if key < 7925028872410 then
                if key < 7925013793184 then
                  4187
                else
                  4187
              else
                if key < 7927786841829 then
                  2028
                else
                  3253
        else
          if key < 7985334892288 then
            if key < 7978414222390 then
              if key < 7968979729882 then
                if key < 7968678162361 then
                  1090
                else
                  276
              else
                if key < 7969278010391 then
                  2016
                else
                  1275
            else
              if key < 7982234204567 then
                if key < 7981488428642 then
                  748
                else
                  403
              else
                if key < 7984237387728 then
                  2639
                else
                  2937
          else
            if key < 7992349249321 then
              if key < 7991548508315 then
                if key < 7990334208234 then
                  3592
                else
                  2481
              else
                if key < 7991595565029 then
                  3476
                else
                  1821
            else
              if key < 8031146258990 then
                if key < 7992375169195 then
                  2332
                else
                  4046
              else
                if key < 8031177854316 then
                  581
                else
                  2509
      else
        if key < 8053110011130 then
          if key < 8040317985728 then
            if key < 8035128745514 then
              if key < 8033370926364 then
                if key < 8032867075732 then
                  2272
                else
                  1661
              else
                if key < 8034854371509 then
                  3127
                else
                  1773
            else
              if key < 8036029418183 then
                if key < 8036029418180 then
                  1337
                else
                  4194
              else
                if key < 8036029418184 then
                  4194
                else
                  4194
          else
            if key < 8051932855913 then
              if key < 8043299040410 then
                if key < 8040322693519 then
                  1387
                else
                  1579
              else
                if key < 8051893686477 then
                  3138
                else
                  1142
            else
              if key < 8052834314554 then
                if key < 8052535036008 then
                  3136
                else
                  811
              else
                if key < 8052923957720 then
                  271
                else
                  643
        else
          if key < 8070155198635 then
            if key < 8059493228485 then
              if key < 8053827313539 then
                if key < 8053812940440 then
                  1302
                else
                  1897
              else
                if key < 8058707291179 then
                  3395
                else
                  1262
            else
              if key < 8066982976977 then
                if key < 8061419736946 then
                  4058
                else
                  3427
              else
                if key < 8068370924553 then
                  394
                else
                  768
          else
            if key < 8077501148886 then
              if key < 8076042100733 then
                if key < 8075811839338 then
                  3642
                else
                  1854
              else
                if key < 8076388428683 then
                  231
                else
                  2921
            else
              if key < 8077829278459 then
                if key < 8077666849742 then
                  191
                else
                  2317
              else
                if key < 8094193449601 then
                  2474
                else
                  756
    else
      if key < 8231038713692 then
        if key < 8157610288382 then
          if key < 8136811899507 then
            if key < 8119612706444 then
              if key < 8100326322320 then
                if key < 8099021213789 then
                  2151
                else
                  1185
              else
                if key < 8112400173778 then
                  1686
                else
                  3441
            else
              if key < 8130938527902 then
                if key < 8130569712915 then
                  4115
                else
                  1194
              else
                if key < 8131326833051 then
                  1692
                else
                  1332
          else
            if key < 8143218291917 then
              if key < 8143025842116 then
                if key < 8141524010096 then
                  4094
                else
                  2342
              else
                if key < 8143037797602 then
                  2945
                else
                  2959
            else
              if key < 8149631911191 then
                if key < 8145682006019 then
                  368
                else
                  2487
              else
                if key < 8150108185272 then
                  1495
                else
                  784
        else
          if key < 8211903155272 then
            if key < 8167879543422 then
              if key < 8159982548670 then
                if key < 8159098564559 then
                  1632
                else
                  3929
              else
                if key < 8160050147171 then
                  2123
                else
                  1600
            else
              if key < 8175138532169 then
                if key < 8171851682732 then
                  1051
                else
                  3096
              else
                if key < 8211216670669 then
                  3077
                else
                  655
          else
            if key < 8223373270920 then
              if key < 8220309639416 then
                if key < 8212977807982 then
                  1858
                else
                  1779
              else
                if key < 8222806508777 then
                  2970
                else
                  843
            else
              if key < 8225612977445 then
                if key < 8223479730984 then
                  241
                else
                  2200
              else
                if key < 8230074497080 then
                  1040
                else
                  1754
      else
        if key < 8260972315036 then
          if key < 8252737474080 then
            if key < 8250162368392 then
              if key < 8246984208011 then
                if key < 8246698569286 then
                  1997
                else
                  355
              else
                if key < 8246990418317 then
                  2460
                else
                  3182
            else
              if key < 8250874255880 then
                if key < 8250516361303 then
                  1377
                else
                  1482
              else
                if key < 8251426418957 then
                  2449
                else
                  3615
          else
            if key < 8259061779161 then
              if key < 8254305504880 then
                if key < 8254288128696 then
                  4047
                else
                  2574
              else
                if key < 8258708753384 then
                  2469
                else
                  3932
            else
              if key < 8260053377538 then
                if key < 8259175904802 then
                  543
                else
                  1625
              else
                if key < 8260757586790 then
                  3585
                else
                  624
        else
          if key < 8261489773022 then
            if key < 8261489772573 then
              if key < 8261489772546 then
                if key < 8261489772542 then
                  3811
                else
                  4233
              else
                if key < 8261489772572 then
                  4233
                else
                  4233
            else
              if key < 8261489772609 then
                if key < 8261489772580 then
                  4233
                else
                  4233
              else
                if key < 8261489773009 then
                  4233
                else
                  4233
          else
            if key < 8261489773042 then
              if key < 8261489773026 then
                if key < 8261489773023 then
                  4233
                else
                  4233
              else
                if key < 8261489773029 then
                  4233
                else
                  4233
            else
              if key < 8261489773073 then
                if key < 8261489773070 then
                  4233
                else
                  4233
              else
                if key < 8272434729276 then
                  4233
                else
                  278

private def bucket10 (key : Nat) : Nat :=
  if key < 8489272975697 then
    if key < 8357781557392 then
      if key < 8303598001179 then
        if key < 8282849795522 then
          if key < 8282849790804 then
            if key < 8282849783052 then
              if key < 8282849782309 then
                if key < 8273528443614 then
                  187
                else
                  1171
              else
                if key < 8282849782402 then
                  4278
                else
                  4273
            else
              if key < 8282849783271 then
                if key < 8282849783078 then
                  4271
                else
                  4270
              else
                if key < 8282849783991 then
                  4274
                else
                  4282
          else
            if key < 8282849794419 then
              if key < 8282849794323 then
                if key < 8282849793991 then
                  4267
                else
                  4269
              else
                if key < 8282849794332 then
                  4281
                else
                  4277
            else
              if key < 8282849794807 then
                if key < 8282849794422 then
                  4275
                else
                  4279
              else
                if key < 8282849795514 then
                  4280
                else
                  4276
        else
          if key < 8291487973602 then
            if key < 8286306824483 then
              if key < 8283770639919 then
                if key < 8282849795596 then
                  4268
                else
                  4283
              else
                if key < 8284646833066 then
                  2148
                else
                  576
            else
              if key < 8290906557538 then
                if key < 8289216657705 then
                  1808
                else
                  1760
              else
                if key < 8291366051679 then
                  4112
                else
                  233
          else
            if key < 8297565297616 then
              if key < 8295454381676 then
                if key < 8291782979269 then
                  4154
                else
                  2772
              else
                if key < 8297337425570 then
                  563
                else
                  3057
            else
              if key < 8303168388484 then
                if key < 8303084253322 then
                  3012
                else
                  505
              else
                if key < 8303494833796 then
                  3202
                else
                  1039
      else
        if key < 8347457848239 then
          if key < 8329546669242 then
            if key < 8322527651771 then
              if key < 8311534987309 then
                if key < 8310931729970 then
                  352
                else
                  693
              else
                if key < 8319449675201 then
                  3142
                else
                  1971
            else
              if key < 8327256433952 then
                if key < 8326949133886 then
                  3056
                else
                  3263
              else
                if key < 8328957353684 then
                  3705
                else
                  816
          else
            if key < 8340253186583 then
              if key < 8329972843039 then
                if key < 8329972376836 then
                  1473
                else
                  2113
              else
                if key < 8333829623520 then
                  3365
                else
                  2745
            else
              if key < 8342339112978 then
                if key < 8341147177541 then
                  2871
                else
                  1050
              else
                if key < 8343782924584 then
                  1534
                else
                  3908
        else
          if key < 8348892116759 then
            if key < 8348892116322 then
              if key < 8348892116292 then
                if key < 8347636162647 then
                  578
                else
                  303
              else
                if key < 8348892116296 then
                  4236
                else
                  4236
            else
              if key < 8348892116359 then
                if key < 8348892116330 then
                  4236
                else
                  4236
              else
                if key < 8348892116632 then
                  4236
                else
                  4236
          else
            if key < 8348892116779 then
              if key < 8348892116773 then
                if key < 8348892116772 then
                  4236
                else
                  4236
              else
                if key < 8348892116776 then
                  4236
                else
                  4236
            else
              if key < 8348892116820 then
                if key < 8348892116792 then
                  4236
                else
                  4236
              else
                if key < 8348892116823 then
                  4236
                else
                  4236
    else
      if key < 8442523558808 then
        if key < 8358230115369 then
          if key < 8358230115114 then
            if key < 8358230112904 then
              if key < 8358230112860 then
                if key < 8358230112730 then
                  651
                else
                  4256
              else
                if key < 8358230112865 then
                  4254
                else
                  4253
            else
              if key < 8358230114410 then
                if key < 8358230113048 then
                  4257
                else
                  4265
              else
                if key < 8358230115048 then
                  4250
                else
                  4252
          else
            if key < 8358230115148 then
              if key < 8358230115133 then
                if key < 8358230115116 then
                  4264
                else
                  4260
              else
                if key < 8358230115134 then
                  4258
                else
                  4262
            else
              if key < 8358230115352 then
                if key < 8358230115211 then
                  4255
                else
                  4263
              else
                if key < 8358230115354 then
                  4259
                else
                  4251
        else
          if key < 8440108705827 then
            if key < 8438791137017 then
              if key < 8358529513817 then
                if key < 8358248899864 then
                  4266
                else
                  1943
              else
                if key < 8437222868196 then
                  1149
                else
                  3824
            else
              if key < 8439752998704 then
                if key < 8439231694317 then
                  1198
                else
                  2835
              else
                if key < 8440096813509 then
                  1334
                else
                  1578
          else
            if key < 8441855027596 then
              if key < 8440776674260 then
                if key < 8440456768492 then
                  1556
                else
                  709
              else
                if key < 8440889423516 then
                  1654
                else
                  1282
            else
              if key < 8442517738861 then
                if key < 8441863543535 then
                  2216
                else
                  2259
              else
                if key < 8442523558805 then
                  455
                else
                  4190
      else
        if key < 8474067623097 then
          if key < 8449188735523 then
            if key < 8446608522072 then
              if key < 8442524788096 then
                if key < 8442523558809 then
                  4190
                else
                  4190
              else
                if key < 8444080416516 then
                  430
                else
                  113
            else
              if key < 8447542145669 then
                if key < 8447538307698 then
                  3710
                else
                  2001
              else
                if key < 8448616081472 then
                  647
                else
                  108
          else
            if key < 8458759331482 then
              if key < 8450662335553 then
                if key < 8449881669330 then
                  3355
                else
                  2992
              else
                if key < 8458345395726 then
                  922
                else
                  3564
            else
              if key < 8463519677227 then
                if key < 8463420141763 then
                  3151
                else
                  3655
              else
                if key < 8463699349514 then
                  2726
                else
                  296
        else
          if key < 8486163451926 then
            if key < 8481612848710 then
              if key < 8479949364573 then
                if key < 8474175656955 then
                  2832
                else
                  832
              else
                if key < 8480368003492 then
                  1124
                else
                  106
            else
              if key < 8482559888722 then
                if key < 8482090777789 then
                  105
                else
                  310
              else
                if key < 8485275758167 then
                  3279
                else
                  3628
          else
            if key < 8488838348882 then
              if key < 8486493336991 then
                if key < 8486245720119 then
                  2558
                else
                  911
              else
                if key < 8487075436805 then
                  2402
                else
                  3817
            else
              if key < 8489272975667 then
                if key < 8489268682210 then
                  4089
                else
                  3640
              else
                if key < 8489272975671 then
                  4240
                else
                  4240
  else
    if key < 8826062686139 then
      if key < 8724477904422 then
        if key < 8495160016808 then
          if key < 8489272976154 then
            if key < 8489272976134 then
              if key < 8489272975734 then
                if key < 8489272975698 then
                  4240
                else
                  4240
              else
                if key < 8489272976007 then
                  4240
                else
                  4240
            else
              if key < 8489272976148 then
                if key < 8489272976147 then
                  4240
                else
                  4240
              else
                if key < 8489272976151 then
                  4240
                else
                  4240
          else
            if key < 8489554027769 then
              if key < 8489272976195 then
                if key < 8489272976167 then
                  4240
                else
                  4240
              else
                if key < 8489272976198 then
                  4240
                else
                  4240
            else
              if key < 8491041579586 then
                if key < 8489629965823 then
                  588
                else
                  2050
              else
                if key < 8494791279028 then
                  109
                else
                  2303
        else
          if key < 8531907376113 then
            if key < 8521332256919 then
              if key < 8509112156970 then
                if key < 8497086978539 then
                  2207
                else
                  1309
              else
                if key < 8517599305232 then
                  586
                else
                  1035
            else
              if key < 8526175473226 then
                if key < 8525168217633 then
                  3489
                else
                  452
              else
                if key < 8530534115204 then
                  117
                else
                  3488
          else
            if key < 8707053990763 then
              if key < 8535905432223 then
                if key < 8534018138684 then
                  1400
                else
                  2825
              else
                if key < 8706925207570 then
                  3764
                else
                  3820
            else
              if key < 8719208051684 then
                if key < 8711947352704 then
                  1853
                else
                  2447
              else
                if key < 8724236596279 then
                  3062
                else
                  2978
      else
        if key < 8821623266353 then
          if key < 8802091341347 then
            if key < 8790789889522 then
              if key < 8726239430880 then
                if key < 8725492278522 then
                  318
                else
                  782
              else
                if key < 8726645246670 then
                  269
                else
                  617
            else
              if key < 8795610678609 then
                if key < 8791104344964 then
                  2751
                else
                  1015
              else
                if key < 8801947476017 then
                  2749
                else
                  1234
          else
            if key < 8806510657227 then
              if key < 8803199665183 then
                if key < 8802347434805 then
                  2877
                else
                  437
              else
                if key < 8806253079172 then
                  1631
                else
                  3812
            else
              if key < 8816764696301 then
                if key < 8816033858022 then
                  1683
                else
                  3391
              else
                if key < 8820991832928 then
                  2833
                else
                  2673
        else
          if key < 8826062674616 then
            if key < 8826062673027 then
              if key < 8825137360507 then
                if key < 8822771789882 then
                  398
                else
                  2821
              else
                if key < 8826062672934 then
                  1212
                else
                  4278
            else
              if key < 8826062673703 then
                if key < 8826062673677 then
                  4273
                else
                  4271
              else
                if key < 8826062673896 then
                  4270
                else
                  4274
          else
            if key < 8826062685044 then
              if key < 8826062684616 then
                if key < 8826062681429 then
                  4282
                else
                  4267
              else
                if key < 8826062684957 then
                  4269
                else
                  4277
            else
              if key < 8826062685115 then
                if key < 8826062685047 then
                  4275
                else
                  4279
              else
                if key < 8826062685432 then
                  4272
                else
                  4280
    else
      if key < 8885573120028 then
        if key < 8861582838047 then
          if key < 8835899188791 then
            if key < 8832167367535 then
              if key < 8826062686221 then
                if key < 8826062686147 then
                  4276
                else
                  4268
              else
                if key < 8826182759651 then
                  4283
                else
                  200
            else
              if key < 8835728239429 then
                if key < 8832222058054 then
                  2564
                else
                  1536
              else
                if key < 8835738024654 then
                  1699
                else
                  780
          else
            if key < 8840749680576 then
              if key < 8840472059552 then
                if key < 8838833611389 then
                  414
                else
                  565
              else
                if key < 8840543901151 then
                  309
                else
                  4069
            else
              if key < 8858848566202 then
                if key < 8841362647380 then
                  1883
                else
                  2239
              else
                if key < 8860914514721 then
                  102
                else
                  851
        else
          if key < 8870631723640 then
            if key < 8867539657151 then
              if key < 8864666623953 then
                if key < 8863408775730 then
                  3719
                else
                  1903
              else
                if key < 8866338736316 then
                  3358
                else
                  3762
            else
              if key < 8870404661902 then
                if key < 8870211979413 then
                  1079
                else
                  4099
              else
                if key < 8870491470827 then
                  1381
                else
                  3482
          else
            if key < 8879245919770 then
              if key < 8871836783239 then
                if key < 8871071411973 then
                  1408
                else
                  2971
              else
                if key < 8874779152707 then
                  1455
                else
                  1647
            else
              if key < 8883110888779 then
                if key < 8882533460114 then
                  2865
                else
                  1179
              else
                if key < 8885307972322 then
                  1989
                else
                  2529
      else
        if key < 8914385891595 then
          if key < 8898204527582 then
            if key < 8886257494822 then
              if key < 8885763560663 then
                if key < 8885757898883 then
                  3738
                else
                  2090
              else
                if key < 8885769673509 then
                  4100
                else
                  3706
            else
              if key < 8894822027846 then
                if key < 8886263912264 then
                  272
                else
                  1998
              else
                if key < 8897800613019 then
                  2797
                else
                  2417
          else
            if key < 8907025713992 then
              if key < 8898509025952 then
                if key < 8898211606505 then
                  744
                else
                  2777
              else
                if key < 8907009599742 then
                  3626
                else
                  2268
            else
              if key < 8908883855953 then
                if key < 8908261166839 then
                  3658
                else
                  3588
              else
                if key < 8913980335388 then
                  2956
                else
                  3541
        else
          if key < 8934548676792 then
            if key < 8920670642380 then
              if key < 8914996857640 then
                if key < 8914704150964 then
                  4143
                else
                  1803
              else
                if key < 8919754088176 then
                  3390
                else
                  1802
            else
              if key < 8930130952234 then
                if key < 8922491769167 then
                  347
                else
                  3788
              else
                if key < 8934476696161 then
                  2952
                else
                  1267
          else
            if key < 8973611694911 then
              if key < 8938198493183 then
                if key < 8934871782640 then
                  1968
                else
                  350
              else
                if key < 8938373168557 then
                  1723
                else
                  2479
            else
              if key < 8977455413165 then
                if key < 8976522727052 then
                  3193
                else
                  1065
              else
                if key < 8977703961390 then
                  1995
                else
                  881

private def bucket11 (key : Nat) : Nat :=
  if key < 9989177944414 then
    if key < 9092874126391 then
      if key < 9031109232713 then
        if key < 9014056506395 then
          if key < 8991006791177 then
            if key < 8982066060072 then
              if key < 8979341977933 then
                if key < 8978800219720 then
                  3332
                else
                  4131
              else
                if key < 8981554503336 then
                  1696
                else
                  3369
            else
              if key < 8984754603345 then
                if key < 8983236144164 then
                  3892
                else
                  1203
              else
                if key < 8989475744489 then
                  3265
                else
                  644
          else
            if key < 9011359029302 then
              if key < 8992545179338 then
                if key < 8991061459770 then
                  2367
                else
                  3220
              else
                if key < 8994083076457 then
                  3980
                else
                  2559
            else
              if key < 9012293388196 then
                if key < 9012071157446 then
                  496
                else
                  3445
              else
                if key < 9014045788539 then
                  3048
                else
                  2556
        else
          if key < 9026700594915 then
            if key < 9016058715059 then
              if key < 9016058715055 then
                if key < 9014487582730 then
                  263
                else
                  104
              else
                if key < 9016058715058 then
                  4193
                else
                  4193
            else
              if key < 9023635130683 then
                if key < 9023491924617 then
                  4193
                else
                  2515
              else
                if key < 9025935193077 then
                  3097
                else
                  2163
          else
            if key < 9029984748163 then
              if key < 9028970475710 then
                if key < 9026716454240 then
                  770
                else
                  1660
              else
                if key < 9028976686513 then
                  1088
                else
                  1518
            else
              if key < 9030707592834 then
                if key < 9030598029190 then
                  4108
                else
                  2416
              else
                if key < 9031023850666 then
                  116
                else
                  3969
      else
        if key < 9065873784161 then
          if key < 9049264114641 then
            if key < 9035506520110 then
              if key < 9035074350545 then
                if key < 9031756666108 then
                  112
                else
                  839
              else
                if key < 9035365943321 then
                  342
                else
                  110
            else
              if key < 9046744597226 then
                if key < 9038829233665 then
                  114
                else
                  107
              else
                if key < 9047395911353 then
                  3587
                else
                  3414
          else
            if key < 9053849426645 then
              if key < 9050188607276 then
                if key < 9049576920857 then
                  3839
                else
                  3334
              else
                if key < 9053768342101 then
                  1843
                else
                  2810
            else
              if key < 9055025844491 then
                if key < 9054338050358 then
                  3510
                else
                  115
              else
                if key < 9065047541072 then
                  1855
                else
                  2653
        else
          if key < 9088771841801 then
            if key < 9073867951779 then
              if key < 9069321920228 then
                if key < 9067730104578 then
                  2667
                else
                  1143
              else
                if key < 9069407572367 then
                  1422
                else
                  2820
            else
              if key < 9082598970430 then
                if key < 9074515948632 then
                  2366
                else
                  4080
              else
                if key < 9088518869771 then
                  1306
                else
                  298
          else
            if key < 9092855685551 then
              if key < 9089254129941 then
                if key < 9088837295507 then
                  2642
                else
                  111
              else
                if key < 9091878063792 then
                  103
                else
                  3514
            else
              if key < 9092874126384 then
                if key < 9092874126383 then
                  118
                else
                  4220
              else
                if key < 9092874126389 then
                  4220
                else
                  4220
    else
      if key < 9110518184651 then
        if key < 9105483913167 then
          if key < 9098958058963 then
            if key < 9092874126479 then
              if key < 9092874126451 then
                if key < 9092874126396 then
                  4220
                else
                  4220
              else
                if key < 9092874126476 then
                  4220
                else
                  4220
            else
              if key < 9092874126483 then
                if key < 9092874126480 then
                  4220
                else
                  4220
              else
                if key < 9092874126489 then
                  4220
                else
                  4220
          else
            if key < 9103043193208 then
              if key < 9100786766642 then
                if key < 9099631956739 then
                  1783
                else
                  2537
              else
                if key < 9103042881490 then
                  3183
                else
                  1197
            else
              if key < 9104534123647 then
                if key < 9104217717559 then
                  2174
                else
                  3050
              else
                if key < 9105363425369 then
                  474
                else
                  2652
        else
          if key < 9105483913648 then
            if key < 9105483913234 then
              if key < 9105483913198 then
                if key < 9105483913197 then
                  4239
                else
                  4239
              else
                if key < 9105483913205 then
                  4239
                else
                  4239
            else
              if key < 9105483913634 then
                if key < 9105483913507 then
                  4239
                else
                  4239
              else
                if key < 9105483913647 then
                  4239
                else
                  4239
          else
            if key < 9105483913695 then
              if key < 9105483913654 then
                if key < 9105483913651 then
                  4239
                else
                  4239
              else
                if key < 9105483913667 then
                  4239
                else
                  4239
            else
              if key < 9105604814571 then
                if key < 9105483913698 then
                  4239
                else
                  4239
              else
                if key < 9108502276222 then
                  3426
                else
                  3322
      else
        if key < 9962947681388 then
          if key < 9111482536396 then
            if key < 9110518184665 then
              if key < 9110518184653 then
                if key < 9110518184652 then
                  4201
                else
                  4201
              else
                if key < 9110518184654 then
                  4201
                else
                  4201
            else
              if key < 9110518184671 then
                if key < 9110518184670 then
                  4201
                else
                  4201
              else
                if key < 9110518184672 then
                  4201
                else
                  4201
          else
            if key < 9121480770505 then
              if key < 9119709818240 then
                if key < 9111493005839 then
                  3896
                else
                  1651
              else
                if key < 9120590201055 then
                  198
                else
                  3552
            else
              if key < 9961397628679 then
                if key < 9954315258992 then
                  480
                else
                  2744
              else
                if key < 9962234073547 then
                  2785
                else
                  1266
        else
          if key < 9974099240955 then
            if key < 9969259014744 then
              if key < 9965065017298 then
                if key < 9964743923851 then
                  2022
                else
                  3902
              else
                if key < 9965178782297 then
                  2645
                else
                  3232
            else
              if key < 9970588978832 then
                if key < 9969410874272 then
                  1049
                else
                  2143
              else
                if key < 9972770358213 then
                  3849
                else
                  1684
          else
            if key < 9984234790417 then
              if key < 9975117940289 then
                if key < 9974876746385 then
                  2906
                else
                  3944
              else
                if key < 9976534534932 then
                  957
                else
                  1359
            else
              if key < 9984401118173 then
                if key < 9984282560652 then
                  3996
                else
                  3881
              else
                if key < 9985882965276 then
                  1120
                else
                  3100
  else
    if key < 10099593639891 then
      if key < 10080277760869 then
        if key < 10027376623169 then
          if key < 10008409438380 then
            if key < 10004161998014 then
              if key < 10000992072441 then
                if key < 9990733270953 then
                  1357
                else
                  2602
              else
                if key < 10003135919238 then
                  2169
                else
                  742
            else
              if key < 10006049040044 then
                if key < 10004169013233 then
                  3003
                else
                  1674
              else
                if key < 10008019260759 then
                  2985
                else
                  1763
          else
            if key < 10019186567742 then
              if key < 10016647302791 then
                if key < 10016567727529 then
                  3970
                else
                  2688
              else
                if key < 10016803816139 then
                  2162
                else
                  1687
            else
              if key < 10023337720821 then
                if key < 10020037914551 then
                  1973
                else
                  1520
              else
                if key < 10026970380179 then
                  3211
                else
                  1876
        else
          if key < 10043793193505 then
            if key < 10038118526016 then
              if key < 10036268413707 then
                if key < 10035914494117 then
                  2857
                else
                  1559
              else
                if key < 10038108686335 then
                  1953
                else
                  1862
            else
              if key < 10042181856964 then
                if key < 10042044548947 then
                  3907
                else
                  545
              else
                if key < 10043789732917 then
                  2983
                else
                  3614
          else
            if key < 10053133246366 then
              if key < 10044583076661 then
                if key < 10044152257398 then
                  615
                else
                  3748
              else
                if key < 10047062372445 then
                  2543
                else
                  2306
            else
              if key < 10061324635804 then
                if key < 10056612356690 then
                  2204
                else
                  2373
              else
                if key < 10079795520667 then
                  2740
                else
                  257
      else
        if key < 10081028161960 then
          if key < 10080278061222 then
            if key < 10080277784913 then
              if key < 10080277779448 then
                if key < 10080277763191 then
                  4312
                else
                  4307
              else
                if key < 10080277780085 then
                  4305
                else
                  4304
            else
              if key < 10080277973230 then
                if key < 10080277802901 then
                  4308
                else
                  4316
              else
                if key < 10080278052917 then
                  4301
                else
                  4303
          else
            if key < 10080278065380 then
              if key < 10080278063607 then
                if key < 10080278061427 then
                  4315
                else
                  4311
              else
                if key < 10080278063679 then
                  4309
                else
                  4313
            else
              if key < 10080278090984 then
                if key < 10080278073321 then
                  4306
                else
                  4314
              else
                if key < 10080278093042 then
                  4310
                else
                  4317
        else
          if key < 10091388239335 then
            if key < 10085395150482 then
              if key < 10081917355851 then
                if key < 10081136455895 then
                  2311
                else
                  3556
              else
                if key < 10083840954346 then
                  2783
                else
                  716
            else
              if key < 10090167537202 then
                if key < 10086813612067 then
                  412
                else
                  1695
              else
                if key < 10091046627977 then
                  1102
                else
                  1390
          else
            if key < 10098716580690 then
              if key < 10094861949729 then
                if key < 10092600815326 then
                  3865
                else
                  1767
              else
                if key < 10095612349336 then
                  987
                else
                  1514
            else
              if key < 10099387571635 then
                if key < 10098797289886 then
                  848
                else
                  4178
              else
                if key < 10099409877869 then
                  646
                else
                  3161
    else
      if key < 10167076034139 then
        if key < 10155817024305 then
          if key < 10136496006492 then
            if key < 10134017699433 then
              if key < 10133754537130 then
                if key < 10133635852695 then
                  3673
                else
                  1741
              else
                if key < 10134017699430 then
                  3566
                else
                  4198
            else
              if key < 10135081811214 then
                if key < 10134017699434 then
                  4198
                else
                  4198
              else
                if key < 10135276727077 then
                  1286
                else
                  4007
          else
            if key < 10138593322234 then
              if key < 10138508938667 then
                if key < 10136980259084 then
                  1807
                else
                  227
              else
                if key < 10138510376046 then
                  2675
                else
                  245
            else
              if key < 10150675041735 then
                if key < 10143355356611 then
                  2781
                else
                  1371
              else
                if key < 10151153999309 then
                  3830
                else
                  3697
        else
          if key < 10165872173271 then
            if key < 10165872173258 then
              if key < 10159989309555 then
                if key < 10158800168963 then
                  3968
                else
                  1190
              else
                if key < 10164412822441 then
                  375
                else
                  444
            else
              if key < 10165872173264 then
                if key < 10165872173259 then
                  4228
                else
                  4228
              else
                if key < 10165872173266 then
                  4228
                else
                  4228
          else
            if key < 10165872173355 then
              if key < 10165872173351 then
                if key < 10165872173326 then
                  4228
                else
                  4228
              else
                if key < 10165872173354 then
                  4228
                else
                  4228
            else
              if key < 10165872173364 then
                if key < 10165872173358 then
                  4228
                else
                  4228
              else
                if key < 10166400661071 then
                  4228
                else
                  1479
      else
        if key < 10174939639264 then
          if key < 10174939627741 then
            if key < 10174939626152 then
              if key < 10167709282267 then
                if key < 10167398620232 then
                  806
                else
                  3601
              else
                if key < 10174939626059 then
                  502
                else
                  4278
            else
              if key < 10174939626828 then
                if key < 10174939626802 then
                  4273
                else
                  4271
              else
                if key < 10174939627021 then
                  4270
                else
                  4274
          else
            if key < 10174939638169 then
              if key < 10174939638073 then
                if key < 10174939634554 then
                  4282
                else
                  4267
              else
                if key < 10174939638082 then
                  4281
                else
                  4277
            else
              if key < 10174939638240 then
                if key < 10174939638172 then
                  4275
                else
                  4279
              else
                if key < 10174939638557 then
                  4272
                else
                  4280
        else
          if key < 10198690298014 then
            if key < 10175506011048 then
              if key < 10174939639346 then
                if key < 10174939639272 then
                  4276
                else
                  4268
              else
                if key < 10175379954041 then
                  4283
                else
                  2274
            else
              if key < 10189261870107 then
                if key < 10179949837713 then
                  2902
                else
                  3852
              else
                if key < 10189975046195 then
                  4034
                else
                  3126
          else
            if key < 10205720978316 then
              if key < 10200033511166 then
                if key < 10199444166294 then
                  2279
                else
                  482
              else
                if key < 10202411686798 then
                  1844
                else
                  1256
            else
              if key < 10206066268482 then
                if key < 10205939701019 then
                  2441
                else
                  983
              else
                if key < 10206450414448 then
                  2392
                else
                  3749

private def bucket12 (key : Nat) : Nat :=
  if key < 10610767798154 then
    if key < 10537238647446 then
      if key < 10271255397546 then
        if key < 10240329848933 then
          if key < 10230209072571 then
            if key < 10210735399426 then
              if key < 10209283901016 then
                if key < 10209092843065 then
                  2729
                else
                  2713
              else
                if key < 10210017819642 then
                  2201
                else
                  2841
            else
              if key < 10211590465263 then
                if key < 10210834076677 then
                  1504
                else
                  371
              else
                if key < 10216704840263 then
                  3140
                else
                  2883
          else
            if key < 10233622410765 then
              if key < 10232335486051 then
                if key < 10230365649011 then
                  883
                else
                  2682
              else
                if key < 10232942433927 then
                  2444
                else
                  1389
            else
              if key < 10237582386134 then
                if key < 10236972079820 then
                  3402
                else
                  1982
              else
                if key < 10240288638084 then
                  2903
                else
                  1108
        else
          if key < 10255816763165 then
            if key < 10244576833207 then
              if key < 10240365408242 then
                if key < 10240337291070 then
                  609
                else
                  1268
              else
                if key < 10243933924309 then
                  1863
                else
                  2911
            else
              if key < 10250336260757 then
                if key < 10248233545077 then
                  3895
                else
                  1448
              else
                if key < 10251964207608 then
                  471
                else
                  3874
          else
            if key < 10258004541786 then
              if key < 10256114422932 then
                if key < 10255843957595 then
                  1544
                else
                  1620
              else
                if key < 10256546706454 then
                  1967
                else
                  3530
            else
              if key < 10267278700491 then
                if key < 10259434255233 then
                  2269
                else
                  3454
              else
                if key < 10271255397542 then
                  583
                else
                  4247
      else
        if key < 10275418128714 then
          if key < 10271255398026 then
            if key < 10271255397609 then
              if key < 10271255397573 then
                if key < 10271255397572 then
                  4247
                else
                  4247
              else
                if key < 10271255397580 then
                  4247
                else
                  4247
            else
              if key < 10271255398009 then
                if key < 10271255397882 then
                  4247
                else
                  4247
              else
                if key < 10271255398023 then
                  4247
                else
                  4247
          else
            if key < 10271255398073 then
              if key < 10271255398042 then
                if key < 10271255398029 then
                  4247
                else
                  4247
              else
                if key < 10271255398070 then
                  4247
                else
                  4247
            else
              if key < 10273086361954 then
                if key < 10271642020202 then
                  4247
                else
                  1665
              else
                if key < 10273204056733 then
                  1421
                else
                  1613
        else
          if key < 10347977369944 then
            if key < 10281888013176 then
              if key < 10277273799707 then
                if key < 10275740830352 then
                  2918
                else
                  1689
              else
                if key < 10280195967459 then
                  1031
                else
                  3300
            else
              if key < 10347612729014 then
                if key < 10347397727110 then
                  3480
                else
                  2220
              else
                if key < 10347694752744 then
                  3172
                else
                  3107
          else
            if key < 10354416821308 then
              if key < 10349769751460 then
                if key < 10348931457544 then
                  3846
                else
                  4011
              else
                if key < 10351295376017 then
                  3905
                else
                  1378
            else
              if key < 10365506165238 then
                if key < 10359964382429 then
                  1717
                else
                  2599
              else
                if key < 10366959742729 then
                  3325
                else
                  2058
    else
      if key < 10556377567833 then
        if key < 10543051394005 then
          if key < 10542206333882 then
            if key < 10542082238855 then
              if key < 10541122004926 then
                if key < 10538591911982 then
                  3042
                else
                  1314
              else
                if key < 10542074981791 then
                  574
                else
                  45
            else
              if key < 10542135033682 then
                if key < 10542133041930 then
                  40
                else
                  38
              else
                if key < 10542150119652 then
                  37
                else
                  41
          else
            if key < 10543014227897 then
              if key < 10542987633257 then
                if key < 10542738610830 then
                  49
                else
                  34
              else
                if key < 10543013585273 then
                  36
                else
                  48
            else
              if key < 10543021263557 then
                if key < 10543021038634 then
                  44
                else
                  42
              else
                if key < 10543026579898 then
                  46
                else
                  39
        else
          if key < 10552590923264 then
            if key < 10547379988882 then
              if key < 10543107259732 then
                if key < 10543106592797 then
                  47
                else
                  43
              else
                if key < 10543113022221 then
                  35
                else
                  50
            else
              if key < 10552590923258 then
                if key < 10549399976944 then
                  1318
                else
                  521
              else
                if key < 10552590923259 then
                  4231
                else
                  4231
          else
            if key < 10552590923354 then
              if key < 10552590923326 then
                if key < 10552590923266 then
                  4231
                else
                  4231
              else
                if key < 10552590923351 then
                  4231
                else
                  4231
            else
              if key < 10552590923358 then
                if key < 10552590923355 then
                  4231
                else
                  4231
              else
                if key < 10552590923364 then
                  4231
                else
                  4231
      else
        if key < 10585994582603 then
          if key < 10564373916779 then
            if key < 10562478880692 then
              if key < 10557088997595 then
                if key < 10557059448529 then
                  2019
                else
                  408
              else
                if key < 10561334329095 then
                  2408
                else
                  4141
            else
              if key < 10563458116597 then
                if key < 10563397627690 then
                  1176
                else
                  1402
              else
                if key < 10564104715142 then
                  3170
                else
                  1857
          else
            if key < 10577127310567 then
              if key < 10572586205179 then
                if key < 10564654872434 then
                  2037
                else
                  3921
              else
                if key < 10576252159013 then
                  1488
                else
                  2017
            else
              if key < 10578512618959 then
                if key < 10578398989607 then
                  1106
                else
                  3052
              else
                if key < 10583025036488 then
                  845
                else
                  3384
        else
          if key < 10593844313514 then
            if key < 10592496841191 then
              if key < 10586684950960 then
                if key < 10585995439740 then
                  305
                else
                  2142
              else
                if key < 10588235661772 then
                  3147
                else
                  677
            else
              if key < 10592979915972 then
                if key < 10592886997010 then
                  3425
                else
                  1336
              else
                if key < 10593761508414 then
                  3085
                else
                  1444
          else
            if key < 10596478636934 then
              if key < 10596478636930 then
                if key < 10594346905195 then
                  2072
                else
                  792
              else
                if key < 10596478636933 then
                  4189
                else
                  4189
            else
              if key < 10599092723989 then
                if key < 10596765798866 then
                  4189
                else
                  401
              else
                if key < 10610460229763 then
                  3340
                else
                  1931
  else
    if key < 10769503236133 then
      if key < 10728538764402 then
        if key < 10715603628363 then
          if key < 10622038151333 then
            if key < 10615378576683 then
              if key < 10614720479014 then
                if key < 10610819557230 then
                  2867
                else
                  3429
              else
                if key < 10615154506758 then
                  1007
                else
                  1261
            else
              if key < 10616107651473 then
                if key < 10615926423035 then
                  793
                else
                  1911
              else
                if key < 10616354360864 then
                  2321
                else
                  2404
          else
            if key < 10634182451323 then
              if key < 10627030381954 then
                if key < 10624361240819 then
                  2104
                else
                  4118
              else
                if key < 10630044651180 then
                  4019
                else
                  3545
            else
              if key < 10714312858164 then
                if key < 10636122204970 then
                  2683
                else
                  674
              else
                if key < 10714344651319 then
                  1540
                else
                  1064
        else
          if key < 10728537337928 then
            if key < 10725190981611 then
              if key < 10716703682984 then
                if key < 10716446213834 then
                  718
                else
                  2707
              else
                if key < 10716709711453 then
                  2909
                else
                  585
            else
              if key < 10728537253457 then
                if key < 10728537241845 then
                  854
                else
                  4329
              else
                if key < 10728537334742 then
                  4324
                else
                  4322
          else
            if key < 10728538743611 then
              if key < 10728537452009 then
                if key < 10728537362066 then
                  4321
                else
                  4325
              else
                if key < 10728538702088 then
                  4333
                else
                  4320
            else
              if key < 10728538755536 then
                if key < 10728538744639 then
                  4332
                else
                  4328
              else
                if key < 10728538755896 then
                  4326
                else
                  4330
      else
        if key < 10743536022426 then
          if key < 10731329851980 then
            if key < 10728538902710 then
              if key < 10728538892423 then
                if key < 10728538804105 then
                  4323
                else
                  4331
              else
                if key < 10728538893490 then
                  4327
                else
                  4319
            else
              if key < 10729620912138 then
                if key < 10729165362117 then
                  4334
                else
                  349
              else
                if key < 10731302384778 then
                  2254
                else
                  1958
          else
            if key < 10736722376486 then
              if key < 10732818998241 then
                if key < 10732232049455 then
                  2085
                else
                  432
              else
                if key < 10734995959728 then
                  1296
                else
                  3206
            else
              if key < 10740861652829 then
                if key < 10737046552980 then
                  3842
                else
                  3141
              else
                if key < 10740866948192 then
                  2485
                else
                  1341
        else
          if key < 10752467430882 then
            if key < 10751517229178 then
              if key < 10744111982990 then
                if key < 10743638423651 then
                  2981
                else
                  3054
              else
                if key < 10744515326053 then
                  3880
                else
                  1725
            else
              if key < 10752217230860 then
                if key < 10751569074480 then
                  2698
                else
                  2826
              else
                if key < 10752464186433 then
                  1938
                else
                  3490
          else
            if key < 10767964172992 then
              if key < 10760786865821 then
                if key < 10752971987055 then
                  4092
                else
                  1944
              else
                if key < 10760945137677 then
                  2693
                else
                  2855
            else
              if key < 10769490111765 then
                if key < 10768968579108 then
                  4045
                else
                  162
              else
                if key < 10769491353869 then
                  1575
                else
                  2331
    else
      if key < 10843217233210 then
        if key < 10815148181066 then
          if key < 10784202868366 then
            if key < 10781698188869 then
              if key < 10777659466304 then
                if key < 10774691862922 then
                  1058
                else
                  3336
              else
                if key < 10778281881051 then
                  3964
                else
                  1646
            else
              if key < 10782086858336 then
                if key < 10782020086388 then
                  4023
                else
                  1474
              else
                if key < 10782322044165 then
                  3810
                else
                  3398
          else
            if key < 10810259994038 then
              if key < 10788921520888 then
                if key < 10785714579769 then
                  1719
                else
                  1624
              else
                if key < 10800630142420 then
                  3939
                else
                  3461
            else
              if key < 10811958368027 then
                if key < 10811911025266 then
                  2578
                else
                  2232
              else
                if key < 10813250559041 then
                  955
                else
                  2013
        else
          if key < 10823884560421 then
            if key < 10820778452441 then
              if key < 10819464502648 then
                if key < 10817359837089 then
                  3294
                else
                  712
              else
                if key < 10820084403309 then
                  3629
                else
                  1246
            else
              if key < 10822639494672 then
                if key < 10821072883323 then
                  1242
                else
                  154
              else
                if key < 10823756704227 then
                  1167
                else
                  1312
          else
            if key < 10827062134815 then
              if key < 10826810963197 then
                if key < 10824428369816 then
                  2623
                else
                  3329
              else
                if key < 10826847217101 then
                  277
                else
                  2318
            else
              if key < 10843217216316 then
                if key < 10843217213994 then
                  1412
                else
                  4312
              else
                if key < 10843217232573 then
                  4307
                else
                  4305
      else
        if key < 10844999553797 then
          if key < 10843217518505 then
            if key < 10843217506042 then
              if key < 10843217256026 then
                if key < 10843217238038 then
                  4304
                else
                  4308
              else
                if key < 10843217426355 then
                  4316
                else
                  4301
            else
              if key < 10843217516732 then
                if key < 10843217514552 then
                  4303
                else
                  4311
              else
                if key < 10843217516804 then
                  4309
                else
                  4313
          else
            if key < 10843217546167 then
              if key < 10843217544109 then
                if key < 10843217526446 then
                  4306
                else
                  4314
              else
                if key < 10843217544323 then
                  4310
                else
                  4302
            else
              if key < 10843621657705 then
                if key < 10843600408038 then
                  4317
                else
                  1748
              else
                if key < 10843704418272 then
                  3468
                else
                  3717
        else
          if key < 10851765444853 then
            if key < 10846360180353 then
              if key < 10845668313889 then
                if key < 10845600317305 then
                  2771
                else
                  3292
              else
                if key < 10846219381916 then
                  886
                else
                  234
            else
              if key < 10850069940404 then
                if key < 10848333178696 then
                  3684
                else
                  3484
              else
                if key < 10851478655257 then
                  2324
                else
                  4096
          else
            if key < 10898790849039 then
              if key < 10859107788241 then
                if key < 10859024568239 then
                  844
                else
                  2212
              else
                if key < 10860031391323 then
                  2604
                else
                  1865
            else
              if key < 10901250563471 then
                if key < 10900380017119 then
                  1281
                else
                  3314
              else
                if key < 10904632897079 then
                  1147
                else
                  3668

private def bucket13 (key : Nat) : Nat :=
  if key < 11190969829576 then
    if key < 10996560401489 then
      if key < 10971880610447 then
        if key < 10937942618988 then
          if key < 10927452528601 then
            if key < 10918255225709 then
              if key < 10915391837690 then
                if key < 10905098267080 then
                  1852
                else
                  1751
              else
                if key < 10915420376932 then
                  3698
                else
                  2790
            else
              if key < 10920246238847 then
                if key < 10919752372208 then
                  1986
                else
                  2647
              else
                if key < 10922440649704 then
                  1962
                else
                  290
          else
            if key < 10934650151345 then
              if key < 10930649048509 then
                if key < 10927994574426 then
                  1976
                else
                  370
              else
                if key < 10932561923889 then
                  2668
                else
                  2501
            else
              if key < 10936639986151 then
                if key < 10936409975708 then
                  417
                else
                  2082
              else
                if key < 10937905561209 then
                  2533
                else
                  4025
        else
          if key < 10951017802891 then
            if key < 10939711143196 then
              if key < 10938792525339 then
                if key < 10938349048985 then
                  1155
                else
                  1532
              else
                if key < 10939424524042 then
                  3756
                else
                  1468
            else
              if key < 10942899793573 then
                if key < 10941573576676 then
                  428
                else
                  2206
              else
                if key < 10942927938855 then
                  2372
                else
                  933
          else
            if key < 10959908754822 then
              if key < 10957905602759 then
                if key < 10951922524790 then
                  3133
                else
                  1175
              else
                if key < 10959281138976 then
                  3699
                else
                  3207
            else
              if key < 10968719940354 then
                if key < 10968402224790 then
                  2361
                else
                  2846
              else
                if key < 10968771068990 then
                  700
                else
                  1618
      else
        if key < 10995805123198 then
          if key < 10977029419788 then
            if key < 10974932741677 then
              if key < 10973738467388 then
                if key < 10972372619476 then
                  3546
                else
                  1310
              else
                if key < 10974409832597 then
                  2455
                else
                  802
            else
              if key < 10975539427696 then
                if key < 10975115608095 then
                  3320
                else
                  3457
              else
                if key < 10975841441103 then
                  1940
                else
                  382
          else
            if key < 10993308254491 then
              if key < 10979518677388 then
                if key < 10977034443419 then
                  213
                else
                  2965
              else
                if key < 10979532549666 then
                  3036
                else
                  3483
            else
              if key < 10995805104619 then
                if key < 10993539279347 then
                  812
                else
                  490
              else
                if key < 10995805106941 then
                  4312
                else
                  4307
        else
          if key < 10995805407357 then
            if key < 10995805316980 then
              if key < 10995805128663 then
                if key < 10995805123835 then
                  4305
                else
                  4304
              else
                if key < 10995805146651 then
                  4308
                else
                  4316
            else
              if key < 10995805404972 then
                if key < 10995805396667 then
                  4301
                else
                  4303
              else
                if key < 10995805405177 then
                  4315
                else
                  4311
          else
            if key < 10995805434734 then
              if key < 10995805409130 then
                if key < 10995805407429 then
                  4309
                else
                  4313
              else
                if key < 10995805417071 then
                  4306
                else
                  4314
            else
              if key < 10995805436792 then
                if key < 10995805434948 then
                  4310
                else
                  4302
              else
                if key < 10995834579009 then
                  4317
                else
                  2598
    else
      if key < 11089130110401 then
        if key < 11021856315959 then
          if key < 11004252389705 then
            if key < 10997701305526 then
              if key < 10997201841982 then
                if key < 10996676344744 then
                  3982
                else
                  1095
              else
                if key < 10997541130526 then
                  1570
                else
                  3128
            else
              if key < 10999923464165 then
                if key < 10997732581577 then
                  3920
                else
                  2845
              else
                if key < 11003253745190 then
                  1241
                else
                  777
          else
            if key < 11012604616729 then
              if key < 11006873855654 then
                if key < 11004265514888 then
                  157
                else
                  2440
              else
                if key < 11007456755285 then
                  2925
                else
                  1598
            else
              if key < 11018721611522 then
                if key < 11015050657679 then
                  1774
                else
                  544
              else
                if key < 11019016684632 then
                  2801
                else
                  3676
        else
          if key < 11080781674588 then
            if key < 11042221001919 then
              if key < 11035588924338 then
                if key < 11034439038451 then
                  1001
                else
                  2530
              else
                if key < 11041635190047 then
                  817
                else
                  3411
            else
              if key < 11043787295116 then
                if key < 11042376264917 then
                  1626
                else
                  2382
              else
                if key < 11043861547933 then
                  2633
                else
                  1109
          else
            if key < 11086513051727 then
              if key < 11084856376363 then
                if key < 11082834125707 then
                  2568
                else
                  511
              else
                if key < 11085101006977 then
                  1733
                else
                  814
            else
              if key < 11087551916132 then
                if key < 11087385024722 then
                  4164
                else
                  3934
              else
                if key < 11088350337258 then
                  341
                else
                  3818
      else
        if key < 11162381513423 then
          if key < 11149247487834 then
            if key < 11105796649808 then
              if key < 11091843491769 then
                if key < 11090766960079 then
                  448
                else
                  1829
              else
                if key < 11105011489227 then
                  549
                else
                  4155
            else
              if key < 11148568576677 then
                if key < 11148566038170 then
                  2287
                else
                  426
              else
                if key < 11149064614660 then
                  1744
                else
                  3565
          else
            if key < 11155874563983 then
              if key < 11151407491771 then
                if key < 11149357566022 then
                  2137
                else
                  4039
              else
                if key < 11153022839139 then
                  867
                else
                  2765
            else
              if key < 11159858041946 then
                if key < 11156391920664 then
                  3272
                else
                  222
              else
                if key < 11160432702201 then
                  156
                else
                  1888
        else
          if key < 11182331865329 then
            if key < 11165573864904 then
              if key < 11162514104402 then
                if key < 11162490675351 then
                  2397
                else
                  599
              else
                if key < 11165191048066 then
                  679
                else
                  1572
            else
              if key < 11174847435845 then
                if key < 11166189237095 then
                  1492
                else
                  265
              else
                if key < 11175076979616 then
                  2955
                else
                  959
          else
            if key < 11190969829509 then
              if key < 11188162767798 then
                if key < 11183619735728 then
                  3359
                else
                  3694
              else
                if key < 11190969829508 then
                  1396
                else
                  4217
            else
              if key < 11190969829516 then
                if key < 11190969829514 then
                  4217
                else
                  4217
              else
                if key < 11190969829521 then
                  4217
                else
                  4217
  else
    if key < 11273572450672 then
      if key < 11206807962320 then
        if key < 11195144177633 then
          if key < 11195144175360 then
            if key < 11190969829608 then
              if key < 11190969829604 then
                if key < 11190969829601 then
                  4217
                else
                  4217
              else
                if key < 11190969829605 then
                  4217
                else
                  4217
            else
              if key < 11195144175211 then
                if key < 11190969829614 then
                  4217
                else
                  4217
              else
                if key < 11195144175230 then
                  4261
                else
                  4256
          else
            if key < 11195144176910 then
              if key < 11195144175404 then
                if key < 11195144175365 then
                  4254
                else
                  4253
              else
                if key < 11195144175548 then
                  4257
                else
                  4265
            else
              if key < 11195144177614 then
                if key < 11195144177548 then
                  4250
                else
                  4252
              else
                if key < 11195144177616 then
                  4264
                else
                  4260
        else
          if key < 11198230726929 then
            if key < 11195144177854 then
              if key < 11195144177648 then
                if key < 11195144177634 then
                  4258
                else
                  4262
              else
                if key < 11195144177852 then
                  4255
                else
                  4259
            else
              if key < 11195611672570 then
                if key < 11195144177869 then
                  4251
                else
                  4266
              else
                if key < 11197596502451 then
                  3538
                else
                  808
          else
            if key < 11203451879440 then
              if key < 11202665440923 then
                if key < 11201329245045 then
                  3775
                else
                  985
              else
                if key < 11203194850597 then
                  225
                else
                  1722
            else
              if key < 11205247919413 then
                if key < 11204950320654 then
                  343
                else
                  2523
              else
                if key < 11205534067096 then
                  4103
                else
                  3654
      else
        if key < 11265020376330 then
          if key < 11225071936519 then
            if key < 11218671302619 then
              if key < 11210392405039 then
                if key < 11209244850384 then
                  2351
                else
                  964
              else
                if key < 11210868680236 then
                  1917
                else
                  2508
            else
              if key < 11219599176828 then
                if key < 11219368914478 then
                  2092
                else
                  2322
              else
                if key < 11219986051922 then
                  361
                else
                  3515
          else
            if key < 11226864329859 then
              if key < 11225716575148 then
                if key < 11225507092108 then
                  1524
                else
                  2572
              else
                if key < 11225796266755 then
                  2273
                else
                  1814
            else
              if key < 11264252601023 then
                if key < 11263167048983 then
                  439
                else
                  3695
              else
                if key < 11264999344808 then
                  2644
                else
                  931
        else
          if key < 11273572439328 then
            if key < 11271267334521 then
              if key < 11269793805884 then
                if key < 11265756549104 then
                  3877
                else
                  912
              else
                if key < 11270364385328 then
                  2907
                else
                  1304
            else
              if key < 11273572438559 then
                if key < 11272807994255 then
                  169
                else
                  1460
              else
                if key < 11273572438652 then
                  4278
                else
                  4273
          else
            if key < 11273572450241 then
              if key < 11273572440241 then
                if key < 11273572439521 then
                  4270
                else
                  4274
              else
                if key < 11273572447054 then
                  4282
                else
                  4267
            else
              if key < 11273572450582 then
                if key < 11273572450573 then
                  4269
                else
                  4281
              else
                if key < 11273572450669 then
                  4277
                else
                  4275
    else
      if key < 11697806772757 then
        if key < 11617721724113 then
          if key < 11274568469483 then
            if key < 11273572451772 then
              if key < 11273572451057 then
                if key < 11273572450740 then
                  4279
                else
                  4272
              else
                if key < 11273572451764 then
                  4280
                else
                  4276
            else
              if key < 11273663135426 then
                if key < 11273572451846 then
                  4268
                else
                  4283
              else
                if key < 11273872451826 then
                  1350
                else
                  3327
          else
            if key < 11278299573648 then
              if key < 11278238043395 then
                if key < 11274948311214 then
                  4021
                else
                  201
              else
                if key < 11278285385765 then
                  3330
                else
                  2164
            else
              if key < 11612809332559 then
                if key < 11278343661210 then
                  1174
                else
                  3416
              else
                if key < 11614002585041 then
                  2243
                else
                  209
        else
          if key < 11667765750691 then
            if key < 11659758720241 then
              if key < 11624553576677 then
                if key < 11619972958786 then
                  3679
                else
                  790
              else
                if key < 11624603638711 then
                  870
                else
                  2761
            else
              if key < 11662864545694 then
                if key < 11660015487146 then
                  3188
                else
                  2802
              else
                if key < 11664197711489 then
                  136
                else
                  1283
          else
            if key < 11684212276113 then
              if key < 11678352430244 then
                if key < 11676746963007 then
                  2039
                else
                  3919
              else
                if key < 11678921255239 then
                  2662
                else
                  3249
            else
              if key < 11685405823180 then
                if key < 11685342360505 then
                  2155
                else
                  460
              else
                if key < 11692439896514 then
                  1778
                else
                  3387
      else
        if key < 11716879134815 then
          if key < 11705130556801 then
            if key < 11700081715110 then
              if key < 11699509557978 then
                if key < 11699322417471 then
                  3599
                else
                  1066
              else
                if key < 11699607196192 then
                  1080
                else
                  3208
            else
              if key < 11702378602110 then
                if key < 11701505148885 then
                  2160
                else
                  495
              else
                if key < 11702605599705 then
                  2171
                else
                  1135
          else
            if key < 11714036778269 then
              if key < 11705972237914 then
                if key < 11705733780353 then
                  4073
                else
                  1464
              else
                if key < 11713216613089 then
                  3866
                else
                  3486
            else
              if key < 11715144380230 then
                if key < 11714513258664 then
                  2027
                else
                  885
              else
                if key < 11716538618166 then
                  893
                else
                  1864
        else
          if key < 11738966968057 then
            if key < 11728683443978 then
              if key < 11727411075679 then
                if key < 11723523548529 then
                  1701
                else
                  2923
              else
                if key < 11728617045195 then
                  3961
                else
                  974
            else
              if key < 11735700018413 then
                if key < 11731221341821 then
                  2609
                else
                  3753
              else
                if key < 11737771317860 then
                  1376
                else
                  2185
          else
            if key < 11759294788648 then
              if key < 11740667063478 then
                if key < 11739556371396 then
                  962
                else
                  1833
              else
                if key < 11756378700538 then
                  1219
                else
                  901
            else
              if key < 11760441221288 then
                if key < 11759709848642 then
                  618
                else
                  1386
              else
                if key < 11761029909095 then
                  2796
                else
                  1059

private def bucket14 (key : Nat) : Nat :=
  if key < 12113601766769 then
    if key < 11937046424446 then
      if key < 11868745971309 then
        if key < 11805961580764 then
          if key < 11781792506429 then
            if key < 11774264017070 then
              if key < 11773294776758 then
                if key < 11769919077115 then
                  722
                else
                  2453
              else
                if key < 11774201295838 then
                  1720
                else
                  4013
            else
              if key < 11775032934619 then
                if key < 11774440147010 then
                  2435
                else
                  3898
              else
                if key < 11776869783883 then
                  1137
                else
                  1937
          else
            if key < 11796762384727 then
              if key < 11782442170134 then
                if key < 11781792788398 then
                  421
                else
                  396
              else
                if key < 11792860118942 then
                  3117
                else
                  3028
            else
              if key < 11798917065820 then
                if key < 11797721784098 then
                  2799
                else
                  1849
              else
                if key < 11800991467641 then
                  1374
                else
                  3754
        else
          if key < 11850118798544 then
            if key < 11842681553829 then
              if key < 11808315989457 then
                if key < 11806693698517 then
                  3553
                else
                  2619
              else
                if key < 11808431887923 then
                  3392
                else
                  3288
            else
              if key < 11844893313457 then
                if key < 11843153178272 then
                  3868
                else
                  1325
              else
                if key < 11845616144328 then
                  1486
                else
                  1828
          else
            if key < 11866067795952 then
              if key < 11857987705959 then
                if key < 11851662271679 then
                  3796
                else
                  4000
              else
                if key < 11858049055176 then
                  2186
                else
                  3977
            else
              if key < 11868055505834 then
                if key < 11866374174816 then
                  487
                else
                  374
              else
                if key < 11868706939942 then
                  3306
                else
                  759
      else
        if key < 11883924012741 then
          if key < 11883272543970 then
            if key < 11877165685559 then
              if key < 11873872409917 then
                if key < 11873837333821 then
                  2370
                else
                  3020
              else
                if key < 11874190364332 then
                  1691
                else
                  3456
            else
              if key < 11880989422863 then
                if key < 11880141819413 then
                  2284
                else
                  1113
              else
                if key < 11882488147067 then
                  256
                else
                  2327
          else
            if key < 11883924001828 then
              if key < 11883924001152 then
                if key < 11883924001059 then
                  3002
                else
                  4278
              else
                if key < 11883924001802 then
                  4273
                else
                  4271
            else
              if key < 11883924002741 then
                if key < 11883924002021 then
                  4270
                else
                  4274
              else
                if key < 11883924009554 then
                  4282
                else
                  4267
        else
          if key < 11883924014346 then
            if key < 11883924013240 then
              if key < 11883924013082 then
                if key < 11883924013073 then
                  4269
                else
                  4281
              else
                if key < 11883924013169 then
                  4277
                else
                  4275
            else
              if key < 11883924014264 then
                if key < 11883924013557 then
                  4272
                else
                  4280
              else
                if key < 11883924014272 then
                  4276
                else
                  4268
          else
            if key < 11893123647545 then
              if key < 11888323662867 then
                if key < 11883958850664 then
                  4283
                else
                  1061
              else
                if key < 11890212710440 then
                  2253
                else
                  2731
            else
              if key < 11935865981395 then
                if key < 11895074535654 then
                  1780
                else
                  3987
              else
                if key < 11936263857707 then
                  2705
                else
                  2179
    else
      if key < 12034064011110 then
        if key < 11969715947859 then
          if key < 11953937161308 then
            if key < 11949984977683 then
              if key < 11948960182463 then
                if key < 11946949875970 then
                  1704
                else
                  4133
              else
                if key < 11949837673815 then
                  1990
                else
                  3630
            else
              if key < 11951766938190 then
                if key < 11951371751457 then
                  1530
                else
                  3388
              else
                if key < 11953216916507 then
                  1415
                else
                  1537
          else
            if key < 11966646711821 then
              if key < 11958550926960 then
                if key < 11957443481647 then
                  3516
                else
                  1442
              else
                if key < 11960073911102 then
                  2456
                else
                  4162
            else
              if key < 11968435689964 then
                if key < 11967642454917 then
                  2100
                else
                  190
              else
                if key < 11968526105738 then
                  3005
                else
                  2694
        else
          if key < 11989910459595 then
            if key < 11982008961291 then
              if key < 11974598461761 then
                if key < 11970026126805 then
                  3228
                else
                  3438
              else
                if key < 11981637631615 then
                  4169
                else
                  1633
            else
              if key < 11987705887828 then
                if key < 11987569971615 then
                  1922
                else
                  1489
              else
                if key < 11987879244646 then
                  1907
                else
                  1893
          else
            if key < 12032599814339 then
              if key < 11991436240769 then
                if key < 11991154520857 then
                  2874
                else
                  2346
              else
                if key < 12030729241834 then
                  757
                else
                  2431
            else
              if key < 12034044016323 then
                if key < 12033458290036 then
                  1576
                else
                  633
              else
                if key < 12034049243303 then
                  713
                else
                  1060
      else
        if key < 12071976008339 then
          if key < 12045497120139 then
            if key < 12038411810597 then
              if key < 12034406611176 then
                if key < 12034369412286 then
                  1834
                else
                  1970
              else
                if key < 12038070651491 then
                  857
                else
                  4001
            else
              if key < 12043570775428 then
                if key < 12038457939602 then
                  2742
                else
                  1238
              else
                if key < 12043619973834 then
                  1879
                else
                  3924
          else
            if key < 12063390319339 then
              if key < 12063045563470 then
                if key < 12061129208315 then
                  3041
                else
                  1681
              else
                if key < 12063250088486 then
                  4140
                else
                  562
            else
              if key < 12064588352582 then
                if key < 12063936628573 then
                  4015
                else
                  3000
              else
                if key < 12065663262723 then
                  3802
                else
                  3525
        else
          if key < 12088339205979 then
            if key < 12073788630741 then
              if key < 12072303381942 then
                if key < 12071993311279 then
                  3631
                else
                  632
              else
                if key < 12073098973327 then
                  611
                else
                  3120
            else
              if key < 12075141063211 then
                if key < 12074729872828 then
                  3765
                else
                  3652
              else
                if key < 12075942727055 then
                  3475
                else
                  2560
          else
            if key < 12110538028859 then
              if key < 12100967607921 then
                if key < 12090794603796 then
                  2323
                else
                  3833
              else
                if key < 12104222470203 then
                  1606
                else
                  1170
            else
              if key < 12112875129779 then
                if key < 12112252139667 then
                  1526
                else
                  3135
              else
                if key < 12113562627241 then
                  3940
                else
                  553
  else
    if key < 12261546558797 then
      if key < 12144117318178 then
        if key < 12117373977571 then
          if key < 12117373954021 then
            if key < 12117373915264 then
              if key < 12117373911548 then
                if key < 12116837229461 then
                  2719
                else
                  3691
              else
                if key < 12117373912013 then
                  4295
                else
                  4290
            else
              if key < 12117373916357 then
                if key < 12117373915392 then
                  4288
                else
                  4287
              else
                if key < 12117373919955 then
                  4291
                else
                  4299
          else
            if key < 12117373972096 then
              if key < 12117373971619 then
                if key < 12117373969958 then
                  4284
                else
                  4286
              else
                if key < 12117373971660 then
                  4298
                else
                  4294
            else
              if key < 12117373972451 then
                if key < 12117373972110 then
                  4292
                else
                  4296
              else
                if key < 12117373974039 then
                  4289
                else
                  4297
        else
          if key < 12125527944335 then
            if key < 12118693575584 then
              if key < 12117373977983 then
                if key < 12117373977614 then
                  4293
                else
                  4285
              else
                if key < 12118301233011 then
                  4300
                else
                  2588
            else
              if key < 12121182072278 then
                if key < 12120531137895 then
                  2221
                else
                  3760
              else
                if key < 12125044458259 then
                  1483
                else
                  1161
          else
            if key < 12135524013864 then
              if key < 12126675123180 then
                if key < 12125922333636 then
                  3687
                else
                  299
              else
                if key < 12135114087009 then
                  1037
                else
                  665
            else
              if key < 12141192162639 then
                if key < 12136089127201 then
                  1235
                else
                  2390
              else
                if key < 12143631907988 then
                  1697
                else
                  1693
      else
        if key < 12254417608338 then
          if key < 12252004947085 then
            if key < 12161997681065 then
              if key < 12158783852548 then
                if key < 12152505424305 then
                  913
                else
                  639
              else
                if key < 12159650522771 then
                  2264
                else
                  2757
            else
              if key < 12172798384890 then
                if key < 12162918097204 then
                  2101
                else
                  1949
              else
                if key < 12251914810040 then
                  2899
                else
                  3264
          else
            if key < 12254416244178 then
              if key < 12254416159707 then
                if key < 12254416148095 then
                  274
                else
                  4329
              else
                if key < 12254416240992 then
                  4324
                else
                  4322
            else
              if key < 12254416358259 then
                if key < 12254416268316 then
                  4321
                else
                  4325
              else
                if key < 12254417209902 then
                  4333
                else
                  4318
        else
          if key < 12254417799740 then
            if key < 12254417662146 then
              if key < 12254417650889 then
                if key < 12254417649861 then
                  4320
                else
                  4332
              else
                if key < 12254417661786 then
                  4328
                else
                  4326
            else
              if key < 12254417710355 then
                if key < 12254417670652 then
                  4330
                else
                  4323
              else
                if key < 12254417798673 then
                  4331
                else
                  4327
          else
            if key < 12257758116326 then
              if key < 12254986893483 then
                if key < 12254417808960 then
                  4319
                else
                  4334
              else
                if key < 12255454379852 then
                  1213
                else
                  4149
            else
              if key < 12258651130710 then
                if key < 12258168153551 then
                  690
                else
                  2328
              else
                if key < 12258709623228 then
                  2893
                else
                  3573
    else
      if key < 12294997693336 then
        if key < 12291360226039 then
          if key < 12264823170038 then
            if key < 12263253533423 then
              if key < 12262614123009 then
                if key < 12262322602151 then
                  703
                else
                  1399
              else
                if key < 12262652470904 then
                  2800
                else
                  3234
            else
              if key < 12263709896452 then
                if key < 12263254034735 then
                  219
                else
                  4054
              else
                if key < 12263834286616 then
                  2098
                else
                  704
          else
            if key < 12278121361298 then
              if key < 12270289314492 then
                if key < 12269422610116 then
                  2394
                else
                  2023
              else
                if key < 12272232115482 then
                  2026
                else
                  733
            else
              if key < 12287095404086 then
                if key < 12280003096164 then
                  1947
                else
                  429
              else
                if key < 12287456315970 then
                  1712
                else
                  2153
        else
          if key < 12294997691029 then
            if key < 12294997690836 then
              if key < 12294354613015 then
                if key < 12292832777852 then
                  523
                else
                  803
              else
                if key < 12294534790951 then
                  2739
                else
                  1104
            else
              if key < 12294997690985 then
                if key < 12294997690855 then
                  4261
                else
                  4256
              else
                if key < 12294997690990 then
                  4254
                else
                  4253
          else
            if key < 12294997693239 then
              if key < 12294997692535 then
                if key < 12294997691173 then
                  4257
                else
                  4265
              else
                if key < 12294997693173 then
                  4250
                else
                  4252
            else
              if key < 12294997693259 then
                if key < 12294997693241 then
                  4264
                else
                  4260
              else
                if key < 12294997693273 then
                  4262
                else
                  4255
      else
        if key < 12330978391334 then
          if key < 12308260483636 then
            if key < 12295765997934 then
              if key < 12294997693479 then
                if key < 12294997693477 then
                  4263
                else
                  4259
              else
                if key < 12294997693494 then
                  4251
                else
                  4266
            else
              if key < 12304301520820 then
                if key < 12303865029761 then
                  498
                else
                  1119
              else
                if key < 12308241103676 then
                  2213
                else
                  4070
          else
            if key < 12323865689290 then
              if key < 12309968540429 then
                if key < 12308870365336 then
                  1407
                else
                  3992
              else
                if key < 12316031420382 then
                  3882
                else
                  1784
            else
              if key < 12327337092397 then
                if key < 12324349698680 then
                  1738
                else
                  2563
              else
                if key < 12330550513228 then
                  1004
                else
                  2008
        else
          if key < 12346610247202 then
            if key < 12335892228357 then
              if key < 12335597862709 then
                if key < 12331089090433 then
                  3772
                else
                  1531
              else
                if key < 12335739407220 then
                  2124
                else
                  4134
            else
              if key < 12342377302380 then
                if key < 12338449401445 then
                  3740
                else
                  160
              else
                if key < 12346573166295 then
                  2989
                else
                  2579
          else
            if key < 12348087761179 then
              if key < 12347013793183 then
                if key < 12347013793180 then
                  865
                else
                  4195
              else
                if key < 12347013793184 then
                  4195
                else
                  4195
            else
              if key < 12348248197238 then
                if key < 12348115896661 then
                  306
                else
                  993
              else
                if key < 12349965201926 then
                  2032
                else
                  663

private def bucket15 (key : Nat) : Nat :=
  if key < 12745437144110 then
    if key < 12647329520211 then
      if key < 12545998276278 then
        if key < 12529379541647 then
          if key < 12523115840902 then
            if key < 12521206607229 then
              if key < 12352711189288 then
                if key < 12350995543207 then
                  3178
                else
                  3690
              else
                if key < 12519308892702 then
                  2552
                else
                  450
            else
              if key < 12521800029402 then
                if key < 12521625735477 then
                  1758
                else
                  2514
              else
                if key < 12523115840901 then
                  3583
                else
                  4215
          else
            if key < 12523115840920 then
              if key < 12523115840904 then
                if key < 12523115840903 then
                  4215
                else
                  4215
              else
                if key < 12523115840915 then
                  4215
                else
                  4215
            else
              if key < 12523115840922 then
                if key < 12523115840921 then
                  4215
                else
                  4215
              else
                if key < 12528436399820 then
                  4215
                else
                  1303
        else
          if key < 12538382075596 then
            if key < 12532759981676 then
              if key < 12529488039477 then
                if key < 12529410979139 then
                  1228
                else
                  4024
              else
                if key < 12530072934029 then
                  3393
                else
                  197
            else
              if key < 12537393721166 then
                if key < 12535507376210 then
                  334
                else
                  1824
              else
                if key < 12537928639171 then
                  509
                else
                  244
          else
            if key < 12544705791741 then
              if key < 12540677137101 then
                if key < 12538599916308 then
                  2114
                else
                  1726
              else
                if key < 12544666826940 then
                  1016
                else
                  1248
            else
              if key < 12545579223980 then
                if key < 12545572037089 then
                  2225
                else
                  2692
              else
                if key < 12545993954923 then
                  262
                else
                  2798
      else
        if key < 12610686779573 then
          if key < 12568301516644 then
            if key < 12562332588404 then
              if key < 12561684799452 then
                if key < 12548307545044 then
                  798
                else
                  1366
              else
                if key < 12562201086790 then
                  3728
                else
                  2831
            else
              if key < 12566139408455 then
                if key < 12563386604238 then
                  1145
                else
                  2922
              else
                if key < 12568230639926 then
                  847
                else
                  4074
          else
            if key < 12606402552426 then
              if key < 12571451977386 then
                if key < 12569804126809 then
                  805
                else
                  1388
              else
                if key < 12606400641616 then
                  4167
                else
                  3962
            else
              if key < 12608481986548 then
                if key < 12608467829764 then
                  3847
                else
                  1525
              else
                if key < 12608797340295 then
                  1919
                else
                  3714
        else
          if key < 12635605036052 then
            if key < 12621709639709 then
              if key < 12613739621290 then
                if key < 12610983141595 then
                  3831
                else
                  4144
              else
                if key < 12616814323328 then
                  468
                else
                  3861
            else
              if key < 12630805126207 then
                if key < 12629617444897 then
                  2024
                else
                  3887
              else
                if key < 12632112465278 then
                  758
                else
                  3985
          else
            if key < 12646212551986 then
              if key < 12640885657214 then
                if key < 12636665716113 then
                  1030
                else
                  2451
              else
                if key < 12643646923507 then
                  3650
                else
                  3664
            else
              if key < 12646940553263 then
                if key < 12646763580179 then
                  3449
                else
                  778
              else
                if key < 12647028188566 then
                  2811
                else
                  1207
    else
      if key < 12686677430834 then
        if key < 12682388210073 then
          if key < 12675135473988 then
            if key < 12653654204596 then
              if key < 12651231709569 then
                if key < 12648454806973 then
                  1564
                else
                  783
              else
                if key < 12652973891526 then
                  4121
                else
                  392
            else
              if key < 12654557760711 then
                if key < 12654376039429 then
                  1458
                else
                  3660
              else
                if key < 12675091455955 then
                  1362
                else
                  461
          else
            if key < 12681998864573 then
              if key < 12677745631394 then
                if key < 12675260601214 then
                  1101
                else
                  1430
              else
                if key < 12679070908705 then
                  688
                else
                  3720
            else
              if key < 12682388210046 then
                if key < 12682388210042 then
                  3422
                else
                  4245
              else
                if key < 12682388210072 then
                  4245
                else
                  4245
        else
          if key < 12682388210529 then
            if key < 12682388210509 then
              if key < 12682388210109 then
                if key < 12682388210080 then
                  4245
                else
                  4245
              else
                if key < 12682388210382 then
                  4245
                else
                  4245
            else
              if key < 12682388210523 then
                if key < 12682388210522 then
                  4245
                else
                  4245
              else
                if key < 12682388210526 then
                  4245
                else
                  4245
          else
            if key < 12685024756952 then
              if key < 12682388210570 then
                if key < 12682388210542 then
                  4245
                else
                  4245
              else
                if key < 12682388210573 then
                  4245
                else
                  4245
            else
              if key < 12685373287078 then
                if key < 12685030649107 then
                  3596
                else
                  1496
              else
                if key < 12685434206444 then
                  2422
                else
                  4128
      else
        if key < 12727725534596 then
          if key < 12727725474513 then
            if key < 12691573755089 then
              if key < 12690020444913 then
                if key < 12688407514447 then
                  2312
                else
                  823
              else
                if key < 12691521335586 then
                  3618
                else
                  3101
            else
              if key < 12692052367773 then
                if key < 12691878532891 then
                  519
                else
                  1449
              else
                if key < 12727725474048 then
                  3653
                else
                  4295
          else
            if key < 12727725482455 then
              if key < 12727725477892 then
                if key < 12727725477764 then
                  4290
                else
                  4288
              else
                if key < 12727725478857 then
                  4287
                else
                  4291
            else
              if key < 12727725534119 then
                if key < 12727725516521 then
                  4299
                else
                  4284
              else
                if key < 12727725534160 then
                  4298
                else
                  4294
        else
          if key < 12729889417071 then
            if key < 12727725540071 then
              if key < 12727725534951 then
                if key < 12727725534610 then
                  4292
                else
                  4296
              else
                if key < 12727725536539 then
                  4289
                else
                  4297
            else
              if key < 12727725540483 then
                if key < 12727725540114 then
                  4293
                else
                  4285
              else
                if key < 12728127990809 then
                  4300
                else
                  1571
          else
            if key < 12735756617710 then
              if key < 12730557398990 then
                if key < 12729927113955 then
                  4043
                else
                  2291
              else
                if key < 12731072096539 then
                  2919
                else
                  525
            else
              if key < 12745437143961 then
                if key < 12745433286040 then
                  4048
                else
                  206
              else
                if key < 12745437143980 then
                  4261
                else
                  4256
  else
    if key < 12865085777742 then
      if key < 12845256158198 then
        if key < 12752915327136 then
          if key < 12745437146383 then
            if key < 12745437145660 then
              if key < 12745437144154 then
                if key < 12745437144115 then
                  4254
                else
                  4253
              else
                if key < 12745437144298 then
                  4257
                else
                  4265
            else
              if key < 12745437146364 then
                if key < 12745437146298 then
                  4250
                else
                  4252
              else
                if key < 12745437146366 then
                  4264
                else
                  4260
          else
            if key < 12745437146602 then
              if key < 12745437146398 then
                if key < 12745437146384 then
                  4258
                else
                  4262
              else
                if key < 12745437146461 then
                  4255
                else
                  4263
            else
              if key < 12746134110836 then
                if key < 12745437146619 then
                  4259
                else
                  4266
              else
                if key < 12752776532319 then
                  3550
                else
                  3869
        else
          if key < 12831753299705 then
            if key < 12806899835551 then
              if key < 12802902574728 then
                if key < 12799336694285 then
                  493
                else
                  4051
              else
                if key < 12803236971152 then
                  3143
                else
                  2376
            else
              if key < 12824127403569 then
                if key < 12807161831634 then
                  2446
                else
                  2354
              else
                if key < 12830341246442 then
                  1585
                else
                  1117
          else
            if key < 12834734811786 then
              if key < 12833779986172 then
                if key < 12833717666741 then
                  3301
                else
                  2133
              else
                if key < 12833792119321 then
                  1380
                else
                  1476
            else
              if key < 12840782771651 then
                if key < 12838885397115 then
                  2703
                else
                  872
              else
                if key < 12841081658808 then
                  2979
                else
                  2993
      else
        if key < 12849795849039 then
          if key < 12849795794955 then
            if key < 12849795787013 then
              if key < 12846478833822 then
                if key < 12845594016694 then
                  2493
                else
                  402
              else
                if key < 12849795786548 then
                  2296
                else
                  4295
            else
              if key < 12849795790392 then
                if key < 12849795790264 then
                  4290
                else
                  4288
              else
                if key < 12849795791357 then
                  4287
                else
                  4291
          else
            if key < 12849795846660 then
              if key < 12849795844958 then
                if key < 12849795829021 then
                  4299
                else
                  4284
              else
                if key < 12849795846619 then
                  4286
                else
                  4298
            else
              if key < 12849795847110 then
                if key < 12849795847096 then
                  4294
                else
                  4292
              else
                if key < 12849795847451 then
                  4296
                else
                  4289
        else
          if key < 12853260688483 then
            if key < 12850248175223 then
              if key < 12849795852614 then
                if key < 12849795852571 then
                  4297
                else
                  4293
              else
                if key < 12849795852983 then
                  4285
                else
                  4300
            else
              if key < 12853194899584 then
                if key < 12851329737732 then
                  499
                else
                  500
              else
                if key < 12853254054197 then
                  1861
                else
                  2258
          else
            if key < 12861483220516 then
              if key < 12861165841117 then
                if key < 12853733809760 then
                  2878
                else
                  1131
              else
                if key < 12861478252148 then
                  4044
                else
                  2490
            else
              if key < 12862468972105 then
                if key < 12862083857223 then
                  3572
                else
                  3290
              else
                if key < 12864908462066 then
                  2584
                else
                  3477
    else
      if key < 12913690106984 then
        if key < 12898179561619 then
          if key < 12881944054089 then
            if key < 12867161303667 then
              if key < 12865938586547 then
                if key < 12865274829934 then
                  1273
                else
                  2144
              else
                if key < 12866890384179 then
                  3259
                else
                  2302
            else
              if key < 12881315577020 then
                if key < 12867293240445 then
                  3933
                else
                  3692
              else
                if key < 12881632235334 then
                  1770
                else
                  2458
          else
            if key < 12885344092634 then
              if key < 12883358686164 then
                if key < 12882725848847 then
                  3591
                else
                  1000
              else
                if key < 12885279415994 then
                  2409
                else
                  3766
            else
              if key < 12888541388722 then
                if key < 12887078391321 then
                  2156
                else
                  2396
              else
                if key < 12898111185523 then
                  2746
                else
                  1339
        else
          if key < 12903116441963 then
            if key < 12899552855683 then
              if key < 12899446848834 then
                if key < 12898491559077 then
                  3622
                else
                  2730
              else
                if key < 12899552855680 then
                  2218
                else
                  4196
            else
              if key < 12901803539886 then
                if key < 12899552855684 then
                  4196
                else
                  4196
              else
                if key < 12902377702426 then
                  4180
                else
                  4067
          else
            if key < 12907186869236 then
              if key < 12906704340884 then
                if key < 12903938528521 then
                  2858
                else
                  3578
              else
                if key < 12906947705880 then
                  1521
                else
                  3487
            else
              if key < 12910979670069 then
                if key < 12907197727138 then
                  2521
                else
                  388
              else
                if key < 12911103967541 then
                  3157
                else
                  842
      else
        if key < 13017355694117 then
          if key < 13004072706608 then
            if key < 12936064897617 then
              if key < 12925253451351 then
                if key < 12913746789461 then
                  2691
                else
                  2990
              else
                if key < 12926959579477 then
                  2211
                else
                  3809
            else
              if key < 13003982122922 then
                if key < 12936551545067 then
                  3543
                else
                  2900
              else
                if key < 13003986088945 then
                  1901
                else
                  2583
          else
            if key < 13005934498528 then
              if key < 13004603854319 then
                if key < 13004422532383 then
                  900
                else
                  1019
              else
                if key < 13004855588808 then
                  3959
                else
                  2699
            else
              if key < 13017355601220 then
                if key < 13014704774005 then
                  1529
                else
                  2461
              else
                if key < 13017355612832 then
                  4329
                else
                  4324
        else
          if key < 13017357114911 then
            if key < 13017356663027 then
              if key < 13017355721441 then
                if key < 13017355697303 then
                  4322
                else
                  4321
              else
                if key < 13017355811384 then
                  4325
                else
                  4333
            else
              if key < 13017357102986 then
                if key < 13017357061463 then
                  4318
                else
                  4320
              else
                if key < 13017357104014 then
                  4332
                else
                  4328
          else
            if key < 13017357251798 then
              if key < 13017357123777 then
                if key < 13017357115271 then
                  4326
                else
                  4330
              else
                if key < 13017357163480 then
                  4323
                else
                  4331
            else
              if key < 13017357262085 then
                if key < 13017357252865 then
                  4327
                else
                  4319
              else
                if key < 13017739513388 then
                  4334
                else
                  1406

private def bucket16 (key : Nat) : Nat :=
  if key < 13254007181046 then
    if key < 13110857721579 then
      if key < 13086687358471 then
        if key < 13054470534170 then
          if key < 13037887742851 then
            if key < 13025298076735 then
              if key < 13021139397579 then
                if key < 13020665854276 then
                  818
                else
                  4076
              else
                if key < 13022202387230 then
                  3419
                else
                  589
            else
              if key < 13028738409634 then
                if key < 13027418520232 then
                  1206
                else
                  1605
              else
                if key < 13037827429347 then
                  1822
                else
                  259
          else
            if key < 13042561646739 then
              if key < 13040939274420 then
                if key < 13039774641353 then
                  1999
                else
                  731
              else
                if key < 13041158775332 then
                  2920
                else
                  3575
            else
              if key < 13051297680511 then
                if key < 13051062671176 then
                  2315
                else
                  1756
              else
                if key < 13052156335578 then
                  4177
                else
                  1562
        else
          if key < 13066571831630 then
            if key < 13054854384963 then
              if key < 13054676588419 then
                if key < 13054658659785 then
                  1125
                else
                  254
              else
                if key < 13054713799101 then
                  626
                else
                  1285
            else
              if key < 13059254164742 then
                if key < 13057488392270 then
                  1880
                else
                  377
              else
                if key < 13063872873667 then
                  1837
                else
                  2134
          else
            if key < 13072696965298 then
              if key < 13071454176776 then
                if key < 13070279502455 then
                  3424
                else
                  1675
              else
                if key < 13072396598894 then
                  4077
                else
                  2325
            else
              if key < 13076101826309 then
                if key < 13075911509786 then
                  2928
                else
                  3912
              else
                if key < 13086335131008 then
                  1583
                else
                  638
      else
        if key < 13100661755739 then
          if key < 13100661753336 then
            if key < 13093489880538 then
              if key < 13088766451059 then
                if key < 13088153724758 then
                  1762
                else
                  2953
              else
                if key < 13090299539613 then
                  224
                else
                  1980
            else
              if key < 13094195069135 then
                if key < 13094124270553 then
                  3165
                else
                  1360
              else
                if key < 13094949422614 then
                  1465
                else
                  2557
          else
            if key < 13100661753529 then
              if key < 13100661753485 then
                if key < 13100661753355 then
                  4261
                else
                  4256
              else
                if key < 13100661753490 then
                  4254
                else
                  4253
            else
              if key < 13100661755035 then
                if key < 13100661753673 then
                  4257
                else
                  4265
              else
                if key < 13100661755673 then
                  4250
                else
                  4252
        else
          if key < 13101021163488 then
            if key < 13100661755836 then
              if key < 13100661755758 then
                if key < 13100661755741 then
                  4264
                else
                  4260
              else
                if key < 13100661755759 then
                  4258
                else
                  4262
            else
              if key < 13100661755979 then
                if key < 13100661755977 then
                  4263
                else
                  4259
              else
                if key < 13100661755994 then
                  4251
                else
                  4266
          else
            if key < 13108597327229 then
              if key < 13103182673210 then
                if key < 13102389391595 then
                  559
                else
                  4137
              else
                if key < 13104708647539 then
                  546
                else
                  488
            else
              if key < 13109543083665 then
                if key < 13109481623652 then
                  3039
                else
                  3246
              else
                if key < 13110086272242 then
                  3688
                else
                  2096
    else
      if key < 13209304333798 then
        if key < 13185502595027 then
          if key < 13140603774619 then
            if key < 13132183150573 then
              if key < 13131536370514 then
                if key < 13112848381791 then
                  2728
                else
                  3891
              else
                if key < 13132111159576 then
                  3807
                else
                  1561
            else
              if key < 13133599458414 then
                if key < 13132247131727 then
                  692
                else
                  1637
              else
                if key < 13135760876020 then
                  1984
                else
                  3547
          else
            if key < 13150198619915 then
              if key < 13143050052680 then
                if key < 13141390464273 then
                  3262
                else
                  2385
              else
                if key < 13148358248258 then
                  2286
                else
                  3472
            else
              if key < 13151272883319 then
                if key < 13150895424611 then
                  3471
                else
                  2808
              else
                if key < 13185476838389 then
                  3747
                else
                  3803
        else
          if key < 13208646154851 then
            if key < 13202249774779 then
              if key < 13188987377759 then
                if key < 13188939116130 then
                  1836
                else
                  2961
              else
                if key < 13189420846209 then
                  301
                else
                  600
            else
              if key < 13205393928320 then
                if key < 13202312665867 then
                  2734
                else
                  998
              else
                if key < 13208416450145 then
                  1666
                else
                  381
          else
            if key < 13209304331615 then
              if key < 13209304331480 then
                if key < 13209304331461 then
                  2804
                else
                  4261
              else
                if key < 13209304331610 then
                  4256
                else
                  4254
            else
              if key < 13209304331798 then
                if key < 13209304331654 then
                  4253
                else
                  4257
              else
                if key < 13209304333160 then
                  4265
                else
                  4250
      else
        if key < 13219047627416 then
          if key < 13209304334119 then
            if key < 13209304333898 then
              if key < 13209304333883 then
                if key < 13209304333866 then
                  4252
                else
                  4260
              else
                if key < 13209304333884 then
                  4258
                else
                  4262
            else
              if key < 13209304334102 then
                if key < 13209304333961 then
                  4255
                else
                  4263
              else
                if key < 13209304334104 then
                  4259
                else
                  4251
          else
            if key < 13212364326351 then
              if key < 13210536208485 then
                if key < 13209328348805 then
                  4266
                else
                  183
              else
                if key < 13211237444760 then
                  1519
                else
                  1682
            else
              if key < 13218172729255 then
                if key < 13218134192757 then
                  2222
                else
                  4082
              else
                if key < 13218459153522 then
                  1364
                else
                  1438
        else
          if key < 13240739025707 then
            if key < 13230117987321 then
              if key < 13227032627067 then
                if key < 13225496939673 then
                  1630
                else
                  3641
              else
                if key < 13227091168403 then
                  1786
                else
                  3373
            else
              if key < 13231731495511 then
                if key < 13231001532233 then
                  2935
                else
                  1951
              else
                if key < 13239396342285 then
                  1706
                else
                  1048
          else
            if key < 13249278835490 then
              if key < 13242908412166 then
                if key < 13242600832742 then
                  1186
                else
                  3963
              else
                if key < 13246363602735 then
                  2542
                else
                  479
            else
              if key < 13253570979145 then
                if key < 13249431915858 then
                  2146
                else
                  753
              else
                if key < 13253944619803 then
                  3397
                else
                  3822
  else
    if key < 13479079722086 then
      if key < 13439115384932 then
        if key < 13265188579514 then
          if key < 13262666622170 then
            if key < 13262666622152 then
              if key < 13262467409633 then
                if key < 13261795570829 then
                  3317
                else
                  281
              else
                if key < 13262666622151 then
                  3497
                else
                  4203
            else
              if key < 13262666622154 then
                if key < 13262666622153 then
                  4203
                else
                  4203
              else
                if key < 13262666622165 then
                  4203
                else
                  4203
          else
            if key < 13264700435516 then
              if key < 13262666622172 then
                if key < 13262666622171 then
                  4203
                else
                  4203
              else
                if key < 13264700373173 then
                  4203
                else
                  1180
            else
              if key < 13264998621604 then
                if key < 13264935340386 then
                  2157
                else
                  3033
              else
                if key < 13265188579508 then
                  457
                else
                  4222
        else
          if key < 13265188579614 then
            if key < 13265188579601 then
              if key < 13265188579521 then
                if key < 13265188579516 then
                  4222
                else
                  4222
              else
                if key < 13265188579576 then
                  4222
                else
                  4222
            else
              if key < 13265188579605 then
                if key < 13265188579604 then
                  4222
                else
                  4222
              else
                if key < 13265188579608 then
                  4222
                else
                  4222
          else
            if key < 13437104800334 then
              if key < 13266390398042 then
                if key < 13266388304154 then
                  4222
                else
                  3879
              else
                if key < 13268033760523 then
                  1634
                else
                  181
            else
              if key < 13438209592641 then
                if key < 13437973971729 then
                  2628
                else
                  2126
              else
                if key < 13438645868517 then
                  3832
                else
                  1667
      else
        if key < 13460147407458 then
          if key < 13460050901008 then
            if key < 13447405342380 then
              if key < 13444718980722 then
                if key < 13444290211363 then
                  940
                else
                  2152
              else
                if key < 13444924196477 then
                  725
                else
                  2986
            else
              if key < 13449567121508 then
                if key < 13447929110423 then
                  2671
                else
                  1956
              else
                if key < 13455414268213 then
                  2840
                else
                  2356
          else
            if key < 13460147352892 then
              if key < 13460147349513 then
                if key < 13460147349048 then
                  240
                else
                  4295
              else
                if key < 13460147352764 then
                  4290
                else
                  4288
            else
              if key < 13460147357455 then
                if key < 13460147353857 then
                  4287
                else
                  4291
              else
                if key < 13460147391521 then
                  4299
                else
                  4284
        else
          if key < 13460147415483 then
            if key < 13460147409610 then
              if key < 13460147409160 then
                if key < 13460147409119 then
                  4286
                else
                  4298
              else
                if key < 13460147409596 then
                  4294
                else
                  4292
            else
              if key < 13460147411539 then
                if key < 13460147409951 then
                  4296
                else
                  4289
              else
                if key < 13460147415071 then
                  4297
                else
                  4293
          else
            if key < 13470842704301 then
              if key < 13462125304315 then
                if key < 13461170826971 then
                  4300
                else
                  395
              else
                if key < 13463969311202 then
                  1085
                else
                  629
            else
              if key < 13477371929089 then
                if key < 13471147142290 then
                  3549
                else
                  3990
              else
                if key < 13477571520921 then
                  1462
                else
                  3584
    else
      if key < 13571316237869 then
        if key < 13479167787683 then
          if key < 13479079724491 then
            if key < 13479079722279 then
              if key < 13479079722235 then
                if key < 13479079722105 then
                  4261
                else
                  4256
              else
                if key < 13479079722240 then
                  4254
                else
                  4253
            else
              if key < 13479079723785 then
                if key < 13479079722423 then
                  4257
                else
                  4265
              else
                if key < 13479079724489 then
                  4250
                else
                  4264
          else
            if key < 13479079724586 then
              if key < 13479079724509 then
                if key < 13479079724508 then
                  4260
                else
                  4258
              else
                if key < 13479079724523 then
                  4262
                else
                  4255
            else
              if key < 13479079724729 then
                if key < 13479079724727 then
                  4263
                else
                  4259
              else
                if key < 13479079724744 then
                  4251
                else
                  4266
        else
          if key < 13556358662694 then
            if key < 13486258612210 then
              if key < 13483829856477 then
                if key < 13482086806114 then
                  2257
                else
                  3109
              else
                if key < 13486238876760 then
                  2262
                else
                  1487
            else
              if key < 13553567794651 then
                if key < 13486409889927 then
                  354
                else
                  3123
              else
                if key < 13555367310441 then
                  1301
                else
                  2002
          else
            if key < 13559517258988 then
              if key < 13558609037910 then
                if key < 13556912739903 then
                  4124
                else
                  1840
              else
                if key < 13559342228677 then
                  1471
                else
                  2000
            else
              if key < 13562860659577 then
                if key < 13561428787067 then
                  1089
                else
                  3130
              else
                if key < 13563444956648 then
                  2055
                else
                  384
      else
        if key < 13589799575573 then
          if key < 13589799537292 then
            if key < 13589799263823 then
              if key < 13589799245244 then
                if key < 13586954368507 then
                  657
                else
                  1523
              else
                if key < 13589799247566 then
                  4312
                else
                  4307
            else
              if key < 13589799269288 then
                if key < 13589799264460 then
                  4305
                else
                  4304
              else
                if key < 13589799287276 then
                  4308
                else
                  4316
          else
            if key < 13589799548054 then
              if key < 13589799545802 then
                if key < 13589799545597 then
                  4303
                else
                  4315
              else
                if key < 13589799547982 then
                  4311
                else
                  4309
            else
              if key < 13589799557696 then
                if key < 13589799549755 then
                  4313
                else
                  4306
              else
                if key < 13589799575359 then
                  4314
                else
                  4310
        else
          if key < 13594686194286 then
            if key < 13591090988820 then
              if key < 13590015979302 then
                if key < 13589799577417 then
                  4302
                else
                  4317
              else
                if key < 13590352273830 then
                  2237
                else
                  1941
            else
              if key < 13592799001360 then
                if key < 13591501107471 then
                  3189
                else
                  3124
              else
                if key < 13592914193473 then
                  2964
                else
                  3863
          else
            if key < 13599623690135 then
              if key < 13597989819228 then
                if key < 13597684631473 then
                  1927
                else
                  4028
              else
                if key < 13597990067648 then
                  1558
                else
                  2314
            else
              if key < 13601876101052 then
                if key < 13600932370548 then
                  3947
                else
                  1702
              else
                if key < 13607121433088 then
                  3922
                else
                  3277

private def bucket17 (key : Nat) : Nat :=
  if key < 14665421747210 then
    if key < 14563402252707 then
      if key < 13646612720220 then
        if key < 13643252826205 then
          if key < 13631761606672 then
            if key < 13616098075139 then
              if key < 13609504223838 then
                if key < 13608868708959 then
                  1150
                else
                  2606
              else
                if key < 13614105784955 then
                  1395
                else
                  2307
            else
              if key < 13625111450291 then
                if key < 13625021297791 then
                  1848
                else
                  1835
              else
                if key < 13631373792016 then
                  1734
                else
                  2065
          else
            if key < 13643252817798 then
              if key < 13639199682414 then
                if key < 13635948024670 then
                  1515
                else
                  3190
              else
                if key < 13642799652744 then
                  1923
                else
                  473
            else
              if key < 13643252821514 then
                if key < 13643252818263 then
                  4295
                else
                  4290
              else
                if key < 13643252822607 then
                  4288
                else
                  4291
        else
          if key < 13643252880289 then
            if key < 13643252877910 then
              if key < 13643252876208 then
                if key < 13643252860271 then
                  4299
                else
                  4284
              else
                if key < 13643252877869 then
                  4286
                else
                  4298
            else
              if key < 13643252878360 then
                if key < 13643252878346 then
                  4294
                else
                  4292
              else
                if key < 13643252878701 then
                  4296
                else
                  4289
          else
            if key < 13643600022980 then
              if key < 13643252883864 then
                if key < 13643252883821 then
                  4297
                else
                  4293
              else
                if key < 13643252884233 then
                  4285
                else
                  4300
            else
              if key < 13644944899852 then
                if key < 13643632057980 then
                  3111
                else
                  3903
              else
                if key < 13645466568005 then
                  2423
                else
                  2908
      else
        if key < 13688089007259 then
          if key < 13661761864326 then
            if key < 13650979604565 then
              if key < 13647836119179 then
                if key < 13647101928410 then
                  1757
                else
                  527
              else
                if key < 13648463060066 then
                  2784
                else
                  984
            else
              if key < 13652849255898 then
                if key < 13652418834884 then
                  2513
                else
                  3394
              else
                if key < 13661568801819 then
                  2616
                else
                  3917
          else
            if key < 13680558169940 then
              if key < 13676568099559 then
                if key < 13675266709671 then
                  3801
                else
                  3255
              else
                if key < 13679107192798 then
                  2380
                else
                  942
            else
              if key < 13683737942260 then
                if key < 13683611097365 then
                  3342
                else
                  791
              else
                if key < 13687826057398 then
                  3758
                else
                  2075
        else
          if key < 14539220580982 then
            if key < 13698164673940 then
              if key < 13697091665836 then
                if key < 13696942317079 then
                  3498
                else
                  2627
              else
                if key < 13697095872141 then
                  914
                else
                  3860
            else
              if key < 14531365004858 then
                if key < 14531028876352 then
                  1287
                else
                  2231
              else
                if key < 14531942763415 then
                  3146
                else
                  3227
          else
            if key < 14553302291541 then
              if key < 14545986903663 then
                if key < 14545553485485 then
                  3059
                else
                  689
              else
                if key < 14550367630828 then
                  1331
                else
                  3729
            else
              if key < 14558637368380 then
                if key < 14558294554139 then
                  924
                else
                  858
              else
                if key < 14562715600573 then
                  591
                else
                  1892
    else
      if key < 14604304911294 then
        if key < 14568160243244 then
          if key < 14567115698709 then
            if key < 14563766041597 then
              if key < 14563692553402 then
                if key < 14563438538026 then
                  62
                else
                  57
              else
                if key < 14563702512164 then
                  55
                else
                  54
            else
              if key < 14564059013160 then
                if key < 14563777942011 then
                  537
                else
                  58
              else
                if key < 14566720397904 then
                  66
                else
                  51
          else
            if key < 14568095270117 then
              if key < 14567777663704 then
                if key < 14567684345198 then
                  3537
                else
                  1645
              else
                if key < 14567965510036 then
                  2316
                else
                  53
            else
              if key < 14568132536921 then
                if key < 14568098483236 then
                  65
                else
                  61
              else
                if key < 14568133661535 then
                  59
                else
                  63
        else
          if key < 14583599777926 then
            if key < 14568563642414 then
              if key < 14568404869953 then
                if key < 14568284313777 then
                  56
                else
                  64
              else
                if key < 14568560307739 then
                  2769
                else
                  60
            else
              if key < 14577506431846 then
                if key < 14568592454859 then
                  52
                else
                  67
              else
                if key < 14578773658696 then
                  2678
                else
                  3274
          else
            if key < 14596175026471 then
              if key < 14589927288164 then
                if key < 14589581918320 then
                  1567
                else
                  1813
              else
                if key < 14590971311058 then
                  1335
                else
                  2680
            else
              if key < 14597271574426 then
                if key < 14596700814507 then
                  965
                else
                  3911
              else
                if key < 14600027228472 then
                  637
                else
                  538
      else
        if key < 14615981960570 then
          if key < 14615981960080 then
            if key < 14615981960042 then
              if key < 14614129051661 then
                if key < 14604718566941 then
                  1789
                else
                  1099
              else
                if key < 14615105133865 then
                  2437
                else
                  946
            else
              if key < 14615981960072 then
                if key < 14615981960046 then
                  4248
                else
                  4248
              else
                if key < 14615981960073 then
                  4248
                else
                  4248
          else
            if key < 14615981960523 then
              if key < 14615981960509 then
                if key < 14615981960382 then
                  4248
                else
                  4248
              else
                if key < 14615981960522 then
                  4248
                else
                  4248
            else
              if key < 14615981960529 then
                if key < 14615981960526 then
                  4248
                else
                  4248
              else
                if key < 14615981960542 then
                  4248
                else
                  4248
        else
          if key < 14634915182917 then
            if key < 14628035719764 then
              if key < 14624974469889 then
                if key < 14615981960573 then
                  4248
                else
                  4248
              else
                if key < 14628033920694 then
                  3047
                else
                  249
            else
              if key < 14633987412846 then
                if key < 14631121320684 then
                  2029
                else
                  2381
              else
                if key < 14634249425396 then
                  2915
                else
                  915
          else
            if key < 14659698989227 then
              if key < 14638472331728 then
                if key < 14638324586398 then
                  2036
                else
                  425
              else
                if key < 14659696064577 then
                  2425
                else
                  3184
            else
              if key < 14661655883636 then
                if key < 14660117819911 then
                  4158
                else
                  3366
              else
                if key < 14664806085038 then
                  4165
                else
                  2614
  else
    if key < 14810502700573 then
      if key < 14756940385276 then
        if key < 14730301039471 then
          if key < 14675199838963 then
            if key < 14670317926735 then
              if key < 14669636346136 then
                if key < 14665936123977 then
                  1193
                else
                  2465
              else
                if key < 14670015482202 then
                  2078
                else
                  1419
            else
              if key < 14674896927646 then
                if key < 14673550919461 then
                  3187
                else
                  1874
              else
                if key < 14674948303321 then
                  2054
                else
                  3396
          else
            if key < 14715958369646 then
              if key < 14712700436605 then
                if key < 14676301705920 then
                  1730
                else
                  3938
              else
                if key < 14714865458670 then
                  1610
                else
                  988
            else
              if key < 14720549952051 then
                if key < 14716036553354 then
                  1505
                else
                  2941
              else
                if key < 14729196395597 then
                  212
                else
                  936
        else
          if key < 14745022291786 then
            if key < 14738081772536 then
              if key < 14734162329026 then
                if key < 14730512974041 then
                  1338
                else
                  3403
              else
                if key < 14734288138815 then
                  667
                else
                  2034
            else
              if key < 14742691842307 then
                if key < 14738663896589 then
                  3603
                else
                  1123
              else
                if key < 14743301892441 then
                  345
                else
                  3926
          else
            if key < 14749305355892 then
              if key < 14748805486210 then
                if key < 14745590438545 then
                  3069
                else
                  862
              else
                if key < 14748936160707 then
                  747
                else
                  1094
            else
              if key < 14754432955326 then
                if key < 14752874769278 then
                  1868
                else
                  203
              else
                if key < 14756016742739 then
                  702
                else
                  2620
      else
        if key < 14808086591369 then
          if key < 14783000256765 then
            if key < 14772296038163 then
              if key < 14765350532413 then
                if key < 14757870357542 then
                  2004
                else
                  891
              else
                if key < 14768152526191 then
                  2386
                else
                  3401
            else
              if key < 14772786301917 then
                if key < 14772553994740 then
                  977
                else
                  1237
              else
                if key < 14772877704171 then
                  1226
                else
                  3004
          else
            if key < 14791391262636 then
              if key < 14784930285761 then
                if key < 14783004542453 then
                  322
                else
                  2159
              else
                if key < 14786452098551 then
                  2488
                else
                  3164
            else
              if key < 14794378189410 then
                if key < 14794205652613 then
                  1494
                else
                  694
              else
                if key < 14807636107132 then
                  2950
                else
                  4085
        else
          if key < 14810502662292 then
            if key < 14810502389460 then
              if key < 14810502372566 then
                if key < 14810502370244 then
                  944
                else
                  4312
              else
                if key < 14810502388823 then
                  4307
                else
                  4305
            else
              if key < 14810502412276 then
                if key < 14810502394288 then
                  4304
                else
                  4308
              else
                if key < 14810502582605 then
                  4316
                else
                  4301
          else
            if key < 14810502673054 then
              if key < 14810502670802 then
                if key < 14810502670597 then
                  4303
                else
                  4315
              else
                if key < 14810502672982 then
                  4311
                else
                  4309
            else
              if key < 14810502682696 then
                if key < 14810502674755 then
                  4313
                else
                  4306
              else
                if key < 14810502700359 then
                  4314
                else
                  4310
    else
      if key < 14849285576926 then
        if key < 14833817158795 then
          if key < 14817462328804 then
            if key < 14811778943051 then
              if key < 14810515474261 then
                if key < 14810502702417 then
                  4302
                else
                  4317
              else
                if key < 14811150070860 then
                  3299
                else
                  762
            else
              if key < 14812850764271 then
                if key < 14812769791922 then
                  3061
                else
                  1384
              else
                if key < 14815511549707 then
                  1994
                else
                  3442
          else
            if key < 14821834885822 then
              if key < 14817926923611 then
                if key < 14817581570991 then
                  1353
                else
                  3104
              else
                if key < 14818002701916 then
                  3102
                else
                  3361
            else
              if key < 14824761869726 then
                if key < 14822248911321 then
                  1461
                else
                  2089
              else
                if key < 14826251744476 then
                  809
                else
                  3551
        else
          if key < 14835420528420 then
            if key < 14835420528401 then
              if key < 14835299438179 then
                if key < 14835260639701 then
                  3321
                else
                  3594
              else
                if key < 14835403143330 then
                  877
                else
                  4055
            else
              if key < 14835420528404 then
                if key < 14835420528402 then
                  4206
                else
                  4206
              else
                if key < 14835420528415 then
                  4206
                else
                  4206
          else
            if key < 14844899186610 then
              if key < 14835420528422 then
                if key < 14835420528421 then
                  4206
                else
                  4206
              else
                if key < 14836856338080 then
                  4206
                else
                  418
            else
              if key < 14848099732541 then
                if key < 14847927508415 then
                  235
                else
                  1200
              else
                if key < 14848490963695 then
                  3778
                else
                  3357
      else
        if key < 14905328492567 then
          if key < 14858000343059 then
            if key < 14852129993364 then
              if key < 14849468491757 then
                if key < 14849402953830 then
                  380
                else
                  531
              else
                if key < 14849471365421 then
                  275
                else
                  4035
            else
              if key < 14856341344902 then
                if key < 14853228677221 then
                  2234
                else
                  1233
              else
                if key < 14857090563401 then
                  3014
                else
                  3935
          else
            if key < 14896783118207 then
              if key < 14859881080040 then
                if key < 14859153568192 then
                  2776
                else
                  1272
              else
                if key < 14896091570976 then
                  3149
                else
                  2951
            else
              if key < 14899674103348 then
                if key < 14898302594807 then
                  3177
                else
                  2706
              else
                if key < 14905143028817 then
                  1480
                else
                  2410
        else
          if key < 14925912372354 then
            if key < 14906940561363 then
              if key < 14906866334523 then
                if key < 14905461154898 then
                  1948
                else
                  1074
              else
                if key < 14906879242589 then
                  2884
                else
                  1655
            else
              if key < 14917339155272 then
                if key < 14907125129902 then
                  997
                else
                  3446
              else
                if key < 14918985568959 then
                  3008
                else
                  3018
          else
            if key < 14928544002858 then
              if key < 14927142491141 then
                if key < 14926629738820 then
                  2792
                else
                  1024
              else
                if key < 14928326050385 then
                  3364
                else
                  2198
            else
              if key < 14928799877544 then
                if key < 14928680747472 then
                  678
                else
                  1208
              else
                if key < 14929782936522 then
                  1278
                else
                  3450

private def bucket18 (key : Nat) : Nat :=
  if key < 15571013786321 then
    if key < 15436575901019 then
      if key < 15016543891833 then
        if key < 14988179253522 then
          if key < 14963218100419 then
            if key < 14934724833792 then
              if key < 14932659458928 then
                if key < 14930213920904 then
                  810
                else
                  2570
              else
                if key < 14933565601117 then
                  1928
                else
                  2338
            else
              if key < 14946376291334 then
                if key < 14934799148070 then
                  3512
                else
                  2421
              else
                if key < 14946761929145 then
                  3661
                else
                  1426
          else
            if key < 14968186884891 then
              if key < 14964378273898 then
                if key < 14963829991694 then
                  2121
                else
                  1046
              else
                if key < 14966820170057 then
                  3452
                else
                  2401
            else
              if key < 14982366333263 then
                if key < 14974833547845 then
                  3254
                else
                  4135
              else
                if key < 14986974463826 then
                  1915
                else
                  1913
        else
          if key < 15009405025259 then
            if key < 15000277080557 then
              if key < 14996714638794 then
                if key < 14988204423988 then
                  4036
                else
                  3958
              else
                if key < 14998581670040 then
                  2480
                else
                  771
            else
              if key < 15003264540858 then
                if key < 15003250599653 then
                  3797
                else
                  3562
              else
                if key < 15005279874083 then
                  2388
                else
                  4014
          else
            if key < 15016543837267 then
              if key < 15016543833888 then
                if key < 15016543833423 then
                  838
                else
                  4295
              else
                if key < 15016543837139 then
                  4290
                else
                  4288
            else
              if key < 15016543841830 then
                if key < 15016543838232 then
                  4287
                else
                  4291
              else
                if key < 15016543875896 then
                  4299
                else
                  4284
      else
        if key < 15038230299734 then
          if key < 15016543899489 then
            if key < 15016543893985 then
              if key < 15016543893535 then
                if key < 15016543893494 then
                  4286
                else
                  4298
              else
                if key < 15016543893971 then
                  4294
                else
                  4292
            else
              if key < 15016543895914 then
                if key < 15016543894326 then
                  4296
                else
                  4289
              else
                if key < 15016543899446 then
                  4297
                else
                  4293
          else
            if key < 15023939600366 then
              if key < 15016999145760 then
                if key < 15016543899858 then
                  4285
                else
                  4300
              else
                if key < 15019317103713 then
                  1788
                else
                  1728
            else
              if key < 15033638368603 then
                if key < 15024930914457 then
                  2700
                else
                  1752
              else
                if key < 15035133081619 then
                  691
                else
                  3075
        else
          if key < 15429215749105 then
            if key < 15424591634572 then
              if key < 15041104561055 then
                if key < 15040134466698 then
                  1055
                else
                  3243
              else
                if key < 15043727302058 then
                  2031
                else
                  2593
            else
              if key < 15425935286019 then
                if key < 15424750600347 then
                  1557
                else
                  1081
              else
                if key < 15427403839230 then
                  1715
                else
                  1619
          else
            if key < 15434685397386 then
              if key < 15431614480816 then
                if key < 15431045485569 then
                  2069
                else
                  735
              else
                if key < 15432600950919 then
                  715
                else
                  389
            else
              if key < 15436366039919 then
                if key < 15435258412920 then
                  2248
                else
                  2724
              else
                if key < 15436545758672 then
                  3163
                else
                  2926
    else
      if key < 15498854154335 then
        if key < 15495713611035 then
          if key < 15478957290290 then
            if key < 15439907903570 then
              if key < 15439741919038 then
                if key < 15439254832703 then
                  602
                else
                  3244
              else
                if key < 15439897176680 then
                  2494
                else
                  3216
            else
              if key < 15475626123196 then
                if key < 15473844164886 then
                  2059
                else
                  4174
              else
                if key < 15475643920535 then
                  530
                else
                  3076
          else
            if key < 15483608766617 then
              if key < 15482317270382 then
                if key < 15478982251809 then
                  596
                else
                  871
              else
                if key < 15482463061610 then
                  1028
                else
                  4049
            else
              if key < 15493429326776 then
                if key < 15493392666785 then
                  1467
                else
                  3823
              else
                if key < 15495713552979 then
                  3479
                else
                  4346
        else
          if key < 15495721121434 then
            if key < 15495714603796 then
              if key < 15495714033394 then
                if key < 15495714017460 then
                  4341
                else
                  4339
              else
                if key < 15495714154082 then
                  4338
                else
                  4342
            else
              if key < 15495721061807 then
                if key < 15495720854191 then
                  4350
                else
                  4337
              else
                if key < 15495721066948 then
                  4349
                else
                  4345
          else
            if key < 15495721805867 then
              if key < 15495721165764 then
                if key < 15495721123233 then
                  4343
                else
                  4347
              else
                if key < 15495721364277 then
                  4340
                else
                  4348
            else
              if key < 15495721857302 then
                if key < 15495721811202 then
                  4344
                else
                  4336
              else
                if key < 15496120792452 then
                  4351
                else
                  3034
      else
        if key < 15528045751348 then
          if key < 15509676603652 then
            if key < 15507230054177 then
              if key < 15501131904440 then
                if key < 15498985095548 then
                  366
                else
                  3082
              else
                if key < 15506122178551 then
                  2271
                else
                  1274
            else
              if key < 15509475533942 then
                if key < 15507308443051 then
                  1582
                else
                  706
              else
                if key < 15509539267640 then
                  1348
                else
                  1975
          else
            if key < 15517122334959 then
              if key < 15514187591026 then
                if key < 15512413892684 then
                  2102
                else
                  3836
              else
                if key < 15514561842609 then
                  449
                else
                  1288
            else
              if key < 15520671048039 then
                if key < 15519195928557 then
                  1313
                else
                  1411
              else
                if key < 15528007142394 then
                  3750
                else
                  3223
        else
          if key < 15543600239733 then
            if key < 15538260108654 then
              if key < 15536639226183 then
                if key < 15531379169769 then
                  1516
                else
                  3746
              else
                if key < 15536993115760 then
                  3859
                else
                  2483
            else
              if key < 15542795104110 then
                if key < 15539286646207 then
                  3158
                else
                  3559
              else
                if key < 15543063050511 then
                  2590
                else
                  297
          else
            if key < 15555025521448 then
              if key < 15550797192694 then
                if key < 15546052473330 then
                  1277
                else
                  941
              else
                if key < 15553839958882 then
                  3649
                else
                  138
            else
              if key < 15557362084711 then
                if key < 15557335607898 then
                  3055
                else
                  2502
              else
                if key < 15570707455884 then
                  1358
                else
                  2998
  else
    if key < 15692613075192 then
      if key < 15615364498163 then
        if key < 15593118267114 then
          if key < 15593118267014 then
            if key < 15575603974019 then
              if key < 15572727857528 then
                if key < 15571219462009 then
                  875
                else
                  3071
              else
                if key < 15573587258703 then
                  608
                else
                  3897
            else
              if key < 15583573570757 then
                if key < 15582749911051 then
                  1742
                else
                  1151
              else
                if key < 15593118267009 then
                  4081
                else
                  4227
          else
            if key < 15593118267101 then
              if key < 15593118267021 then
                if key < 15593118267016 then
                  4227
                else
                  4227
              else
                if key < 15593118267076 then
                  4227
                else
                  4227
            else
              if key < 15593118267105 then
                if key < 15593118267104 then
                  4227
                else
                  4227
              else
                if key < 15593118267108 then
                  4227
                else
                  4227
        else
          if key < 15599153548778 then
            if key < 15598003782639 then
              if key < 15596552279160 then
                if key < 15593119018494 then
                  4227
                else
                  1909
              else
                if key < 15596733705758 then
                  79
                else
                  74
            else
              if key < 15598371223610 then
                if key < 15598053576448 then
                  72
                else
                  71
              else
                if key < 15598430725683 then
                  554
                else
                  75
          else
            if key < 15613143005148 then
              if key < 15610613489644 then
                if key < 15599836081429 then
                  552
                else
                  83
              else
                if key < 15610872716153 then
                  2715
                else
                  2843
            else
              if key < 15615119509173 then
                if key < 15614113498051 then
                  68
                else
                  1955
              else
                if key < 15615348275915 then
                  3554
                else
                  3507
      else
        if key < 15622359227697 then
          if key < 15620033431808 then
            if key < 15618179246633 then
              if key < 15617962741617 then
                if key < 15617887279026 then
                  4109
                else
                  1961
              else
                if key < 15618051242633 then
                  1662
                else
                  3335
            else
              if key < 15619368565809 then
                if key < 15618429334147 then
                  3231
                else
                  2333
              else
                if key < 15620017366213 then
                  70
                else
                  82
          else
            if key < 15620962584514 then
              if key < 15620209323304 then
                if key < 15620203700232 then
                  78
                else
                  76
              else
                if key < 15620342231846 then
                  80
                else
                  73
            else
              if key < 15622339936172 then
                if key < 15621565365394 then
                  81
                else
                  2786
              else
                if key < 15622342554320 then
                  2608
                else
                  77
        else
          if key < 15665809302941 then
            if key < 15657753032138 then
              if key < 15622774340769 then
                if key < 15622503289922 then
                  69
                else
                  84
              else
                if key < 15656961672859 then
                  2503
                else
                  2710
            else
              if key < 15658165107226 then
                if key < 15657784132355 then
                  2872
                else
                  3910
              else
                if key < 15659454954611 then
                  1086
                else
                  2128
          else
            if key < 15669021733026 then
              if key < 15667160418540 then
                if key < 15667073174859 then
                  2868
                else
                  2695
              else
                if key < 15668718404303 then
                  2167
                else
                  1414
            else
              if key < 15689776737016 then
                if key < 15673409309109 then
                  1510
                else
                  3291
              else
                if key < 15692589044651 then
                  3302
                else
                  2737
    else
      if key < 15764637564579 then
        if key < 15730503467257 then
          if key < 15700484113096 then
            if key < 15697537860114 then
              if key < 15695887163644 then
                if key < 15692848208710 then
                  3258
                else
                  4062
              else
                if key < 15697105286610 then
                  1942
                else
                  3665
            else
              if key < 15697870239291 then
                if key < 15697539905259 then
                  666
                else
                  1584
              else
                if key < 15700477902576 then
                  179
                else
                  1592
          else
            if key < 15725179411309 then
              if key < 15702020329483 then
                if key < 15700543524417 then
                  2348
                else
                  1075
              else
                if key < 15705289626676 then
                  2534
                else
                  645
            else
              if key < 15727450607226 then
                if key < 15726486658360 then
                  3154
                else
                  3353
              else
                if key < 15729177456445 then
                  1830
                else
                  1352
        else
          if key < 15744436749005 then
            if key < 15741681197777 then
              if key < 15734397570917 then
                if key < 15732855553367 then
                  2994
                else
                  3966
              else
                if key < 15741324675273 then
                  2697
                else
                  3981
            else
              if key < 15743856067427 then
                if key < 15742420846651 then
                  577
                else
                  3799
              else
                if key < 15744193625980 then
                  1003
                else
                  631
          else
            if key < 15761518288097 then
              if key < 15749342433964 then
                if key < 15744534338819 then
                  1663
                else
                  1659
              else
                if key < 15760416147984 then
                  670
                else
                  982
            else
              if key < 15763127775690 then
                if key < 15763045088164 then
                  4040
                else
                  3928
              else
                if key < 15763461635433 then
                  1491
                else
                  3827
      else
        if key < 15801065572096 then
          if key < 15779677157989 then
            if key < 15771065055922 then
              if key < 15765951898848 then
                if key < 15765898887755 then
                  3415
                else
                  654
              else
                if key < 15766471157210 then
                  3686
                else
                  3619
            else
              if key < 15776231658404 then
                if key < 15774041685580 then
                  2412
                else
                  1736
              else
                if key < 15778948506057 then
                  3509
                else
                  2549
          else
            if key < 15789444594666 then
              if key < 15782528657721 then
                if key < 15781600242598 then
                  555
                else
                  1641
              else
                if key < 15784076388522 then
                  3131
                else
                  658
            else
              if key < 15796353677897 then
                if key < 15796273254513 then
                  3845
                else
                  2594
              else
                if key < 15797634948191 then
                  906
                else
                  3956
        else
          if key < 15802381044323 then
            if key < 15802381033078 then
              if key < 15802381032402 then
                if key < 15802381032309 then
                  1806
                else
                  4278
              else
                if key < 15802381033052 then
                  4273
                else
                  4271
            else
              if key < 15802381033991 then
                if key < 15802381033271 then
                  4270
                else
                  4274
              else
                if key < 15802381043991 then
                  4282
                else
                  4269
          else
            if key < 15802381044490 then
              if key < 15802381044419 then
                if key < 15802381044332 then
                  4281
                else
                  4277
              else
                if key < 15802381044422 then
                  4275
                else
                  4279
            else
              if key < 15802381045514 then
                if key < 15802381044807 then
                  4272
                else
                  4280
              else
                if key < 15802381045522 then
                  4276
                else
                  4268

private def bucket19 (key : Nat) : Nat :=
  if key < 16118667506921 then
    if key < 15985567043332 then
      if key < 15904413365070 then
        if key < 15859450815990 then
          if key < 15854721166292 then
            if key < 15843788041295 then
              if key < 15803133850332 then
                if key < 15802708665205 then
                  4283
                else
                  2280
              else
                if key < 15840030217554 then
                  1116
                else
                  2197
            else
              if key < 15850186273930 then
                if key < 15844148559013 then
                  3013
                else
                  2881
              else
                if key < 15851260220222 then
                  2454
                else
                  3027
          else
            if key < 15859165263510 then
              if key < 15855482628710 then
                if key < 15855066684954 then
                  2672
                else
                  963
              else
                if key < 15856178055851 then
                  2974
                else
                  3478
            else
              if key < 15859450815855 then
                if key < 15859450815836 then
                  804
                else
                  4261
              else
                if key < 15859450815985 then
                  4256
                else
                  4254
        else
          if key < 15859450818273 then
            if key < 15859450818239 then
              if key < 15859450817535 then
                if key < 15859450816029 then
                  4253
                else
                  4257
              else
                if key < 15859450818173 then
                  4250
                else
                  4252
            else
              if key < 15859450818258 then
                if key < 15859450818241 then
                  4264
                else
                  4260
              else
                if key < 15859450818259 then
                  4258
                else
                  4262
          else
            if key < 15859450818494 then
              if key < 15859450818477 then
                if key < 15859450818336 then
                  4255
                else
                  4263
              else
                if key < 15859450818479 then
                  4259
                else
                  4251
            else
              if key < 15860394441167 then
                if key < 15859561746648 then
                  4266
                else
                  1694
              else
                if key < 15904327313944 then
                  3209
                else
                  2595
      else
        if key < 15954116930210 then
          if key < 15928768249082 then
            if key < 15916067553457 then
              if key < 15912819183888 then
                if key < 15912582470084 then
                  3064
                else
                  2249
              else
                if key < 15915912283395 then
                  972
                else
                  1122
            else
              if key < 15919710619095 then
                if key < 15919280138959 then
                  1552
                else
                  2030
              else
                if key < 15919719614445 then
                  266
                else
                  2046
          else
            if key < 15949478079855 then
              if key < 15939826529197 then
                if key < 15935147619047 then
                  3311
                else
                  2398
              else
                if key < 15941269094720 then
                  729
                else
                  4142
            else
              if key < 15950788142608 then
                if key < 15950349856994 then
                  2932
                else
                  3646
              else
                if key < 15953449360295 then
                  932
                else
                  1263
        else
          if key < 15967155943480 then
            if key < 15958391760365 then
              if key < 15956601120391 then
                if key < 15955622704952 then
                  2053
                else
                  2527
              else
                if key < 15956919605955 then
                  2450
                else
                  1259
            else
              if key < 15964069167367 then
                if key < 15959340211489 then
                  171
                else
                  150
              else
                if key < 15966224817110 then
                  436
                else
                  1184
          else
            if key < 15971810864889 then
              if key < 15969381208472 then
                if key < 15967246657277 then
                  3213
                else
                  4003
              else
                if key < 15971163947617 then
                  146
                else
                  442
            else
              if key < 15972450145855 then
                if key < 15971902674265 then
                  1329
                else
                  2442
              else
                if key < 15975169192833 then
                  2640
                else
                  3346
    else
      if key < 16076004950673 then
        if key < 16069114475527 then
          if key < 16065754131444 then
            if key < 15987263429259 then
              if key < 15986189595565 then
                if key < 15985682099761 then
                  873
                else
                  1594
              else
                if key < 15987082159738 then
                  2330
                else
                  294
            else
              if key < 15988711635330 then
                if key < 15988338017826 then
                  2335
                else
                  1429
              else
                if key < 16065440811460 then
                  3610
                else
                  287
          else
            if key < 16069113506617 then
              if key < 16069113413720 then
                if key < 16068509154265 then
                  4122
                else
                  376
              else
                if key < 16069113425332 then
                  4329
                else
                  4324
            else
              if key < 16069113533941 then
                if key < 16069113509803 then
                  4322
                else
                  4321
              else
                if key < 16069113623884 then
                  4325
                else
                  4333
        else
          if key < 16069115064298 then
            if key < 16069114927411 then
              if key < 16069114915486 then
                if key < 16069114873963 then
                  4318
                else
                  4320
              else
                if key < 16069114916514 then
                  4332
                else
                  4328
            else
              if key < 16069114936277 then
                if key < 16069114927771 then
                  4326
                else
                  4330
              else
                if key < 16069114975980 then
                  4323
                else
                  4331
          else
            if key < 16071029383944 then
              if key < 16069115074585 then
                if key < 16069115065365 then
                  4327
                else
                  4319
              else
                if key < 16070826588682 then
                  4334
                else
                  2175
            else
              if key < 16071549435114 then
                if key < 16071135632279 then
                  1765
                else
                  3485
              else
                if key < 16075798973673 then
                  3734
                else
                  144
      else
        if key < 16092818575583 then
          if key < 16081368913196 then
            if key < 16079313393386 then
              if key < 16078025112735 then
                if key < 16078021338514 then
                  312
                else
                  3201
              else
                if key < 16078035961761 then
                  2788
                else
                  4175
            else
              if key < 16080423130582 then
                if key < 16080130115180 then
                  148
                else
                  3383
              else
                if key < 16081028930277 then
                  533
                else
                  3309
          else
            if key < 16087820433809 then
              if key < 16084828245517 then
                if key < 16084124253330 then
                  903
                else
                  251
              else
                if key < 16087820433805 then
                  3701
                else
                  4182
            else
              if key < 16088519652558 then
                if key < 16088519652555 then
                  4182
                else
                  4185
              else
                if key < 16088519652559 then
                  4185
                else
                  4185
        else
          if key < 16107462193316 then
            if key < 16103377045772 then
              if key < 16102824357697 then
                if key < 16094693237233 then
                  221
                else
                  3501
              else
                if key < 16103347809119 then
                  176
                else
                  1205
            else
              if key < 16106185227605 then
                if key < 16103571440817 then
                  2341
                else
                  2631
              else
                if key < 16106649751679 then
                  2357
                else
                  1210
          else
            if key < 16110420620038 then
              if key < 16109221635514 then
                if key < 16107622294636 then
                  534
                else
                  3791
              else
                if key < 16109527977558 then
                  2482
                else
                  3269
            else
              if key < 16111886866072 then
                if key < 16111854568017 then
                  4113
                else
                  861
              else
                if key < 16118667506917 then
                  2856
                else
                  4243
  else
    if key < 16361175053702 then
      if key < 16167563994008 then
        if key < 16129618426639 then
          if key < 16118667507401 then
            if key < 16118667506984 then
              if key < 16118667506948 then
                if key < 16118667506947 then
                  4243
                else
                  4243
              else
                if key < 16118667506955 then
                  4243
                else
                  4243
            else
              if key < 16118667507384 then
                if key < 16118667507257 then
                  4243
                else
                  4243
              else
                if key < 16118667507397 then
                  4243
                else
                  4243
          else
            if key < 16118667507448 then
              if key < 16118667507417 then
                if key < 16118667507404 then
                  4243
                else
                  4243
              else
                if key < 16118667507445 then
                  4243
                else
                  4243
            else
              if key < 16124784068057 then
                if key < 16122027665394 then
                  4243
                else
                  458
              else
                if key < 16127722746308 then
                  3540
                else
                  2095
        else
          if key < 16154025653859 then
            if key < 16147295612934 then
              if key < 16138456286113 then
                if key < 16131130649302 then
                  1436
                else
                  3204
              else
                if key < 16140607564265 then
                  2629
                else
                  3098
            else
              if key < 16148566284955 then
                if key < 16148150184946 then
                  1891
                else
                  2229
              else
                if key < 16153184300365 then
                  2621
                else
                  1882
          else
            if key < 16155570104932 then
              if key < 16154282532232 then
                if key < 16154091239602 then
                  2071
                else
                  1895
              else
                if key < 16155540210444 then
                  3413
                else
                  1747
            else
              if key < 16161049545227 then
                if key < 16155735962096 then
                  2292
                else
                  2912
              else
                if key < 16162381232261 then
                  3955
                else
                  141
      else
        if key < 16336381606823 then
          if key < 16336381488855 then
            if key < 16336381295073 then
              if key < 16336381276494 then
                if key < 16167570173026 then
                  1165
                else
                  3867
              else
                if key < 16336381278816 then
                  4312
                else
                  4307
            else
              if key < 16336381300538 then
                if key < 16336381295710 then
                  4305
                else
                  4304
              else
                if key < 16336381318526 then
                  4308
                else
                  4316
          else
            if key < 16336381579232 then
              if key < 16336381576847 then
                if key < 16336381568542 then
                  4301
                else
                  4303
              else
                if key < 16336381577052 then
                  4315
                else
                  4311
            else
              if key < 16336381588946 then
                if key < 16336381579304 then
                  4309
                else
                  4313
              else
                if key < 16336381606609 then
                  4314
                else
                  4310
        else
          if key < 16353364777926 then
            if key < 16344835189614 then
              if key < 16341423522392 then
                if key < 16336381608667 then
                  4302
                else
                  4317
              else
                if key < 16343043198654 then
                  4012
                else
                  1627
            else
              if key < 16350667704864 then
                if key < 16346981588947 then
                  2283
                else
                  1298
              else
                if key < 16350753034722 then
                  2166
                else
                  1006
          else
            if key < 16359332863858 then
              if key < 16354927429346 then
                if key < 16353868308976 then
                  4078
                else
                  1005
              else
                if key < 16359280161105 then
                  3331
                else
                  1164
            else
              if key < 16359723782398 then
                if key < 16359402716728 then
                  1522
                else
                  2182
              else
                if key < 16360265321295 then
                  2958
                else
                  3621
    else
      if key < 16454258537986 then
        if key < 16428080522383 then
          if key < 16382290775880 then
            if key < 16376315180583 then
              if key < 16376191829146 then
                if key < 16361299262913 then
                  2524
                else
                  3606
              else
                if key < 16376264866654 then
                  3685
                else
                  1869
            else
              if key < 16378518679152 then
                if key < 16376548174458 then
                  3324
                else
                  3448
              else
                if key < 16381307545404 then
                  1768
                else
                  610
          else
            if key < 16423253256665 then
              if key < 16421895276154 then
                if key < 16385943052639 then
                  229
                else
                  2618
              else
                if key < 16422807330832 then
                  1640
                else
                  1842
            else
              if key < 16427268873171 then
                if key < 16425522993614 then
                  3873
                else
                  953
              else
                if key < 16427268930666 then
                  2641
                else
                  211
        else
          if key < 16432105885834 then
            if key < 16431046212982 then
              if key < 16429986532202 then
                if key < 16428411556990 then
                  1156
                else
                  772
              else
                if key < 16430129228410 then
                  3715
                else
                  2807
            else
              if key < 16431962273928 then
                if key < 16431073412055 then
                  1355
                else
                  3368
              else
                if key < 16431973092542 then
                  1586
                else
                  1933
          else
            if key < 16450352660759 then
              if key < 16446365572546 then
                if key < 16444303472296 then
                  3420
                else
                  2003
              else
                if key < 16446930301672 then
                  1877
                else
                  3511
            else
              if key < 16451363193552 then
                if key < 16450981709704 then
                  684
                else
                  2051
              else
                if key < 16451789204792 then
                  1307
                else
                  2664
      else
        if key < 16500469559854 then
          if key < 16472860498570 then
            if key < 16465230592270 then
              if key < 16460733139948 then
                if key < 16456089498354 then
                  1979
                else
                  2178
              else
                if key < 16460762173269 then
                  3423
                else
                  348
            else
              if key < 16469949878308 then
                if key < 16467702818265 then
                  307
                else
                  4005
              else
                if key < 16472683413698 then
                  3620
                else
                  3293
          else
            if key < 16493000227160 then
              if key < 16492169711988 then
                if key < 16490289986755 then
                  1140
                else
                  1993
              else
                if key < 16493000215882 then
                  1025
                else
                  387
            else
              if key < 16496050477832 then
                if key < 16495553161398 then
                  362
                else
                  1794
              else
                if key < 16496478354477 then
                  3943
                else
                  2336
        else
          if key < 16511905162013 then
            if key < 16506272586295 then
              if key < 16503266833209 then
                if key < 16503251341684 then
                  2660
                else
                  3967
              else
                if key < 16504652474558 then
                  1204
                else
                  3086
            else
              if key < 16507493208352 then
                if key < 16506549761140 then
                  2685
                else
                  3726
              else
                if key < 16511905161548 then
                  879
                else
                  4295
          else
            if key < 16511905169955 then
              if key < 16511905165392 then
                if key < 16511905165264 then
                  4290
                else
                  4288
              else
                if key < 16511905166357 then
                  4287
                else
                  4291
            else
              if key < 16511905219958 then
                if key < 16511905204021 then
                  4299
                else
                  4284
              else
                if key < 16511905221619 then
                  4286
                else
                  4298

private def bucket20 (key : Nat) : Nat :=
  if key < 16838494994666 then
    if key < 16696882688703 then
      if key < 16551705792259 then
        if key < 16535077222294 then
          if key < 16515836963196 then
            if key < 16511905224039 then
              if key < 16511905222110 then
                if key < 16511905222096 then
                  4294
                else
                  4292
              else
                if key < 16511905222451 then
                  4296
                else
                  4289
            else
              if key < 16511905227983 then
                if key < 16511905227614 then
                  4297
                else
                  4285
              else
                if key < 16512276911483 then
                  4300
                else
                  2064
          else
            if key < 16524221819161 then
              if key < 16523263798648 then
                if key < 16523038914892 then
                  2518
                else
                  300
              else
                if key < 16523568446676 then
                  2080
                else
                  764
            else
              if key < 16526278100476 then
                if key < 16526067795086 then
                  1111
                else
                  1885
              else
                if key < 16527910826053 then
                  434
                else
                  1328
        else
          if key < 16543914862016 then
            if key < 16537800657220 then
              if key < 16536227274509 then
                if key < 16535858943164 then
                  2099
                else
                  2844
              else
                if key < 16537142279330 then
                  2550
                else
                  2122
            else
              if key < 16542555149796 then
                if key < 16537886056765 then
                  4146
                else
                  3544
              else
                if key < 16542740438694 then
                  4042
                else
                  1172
          else
            if key < 16549288010735 then
              if key < 16545340497209 then
                if key < 16544772588677 then
                  220
                else
                  1549
              else
                if key < 16546989970445 then
                  1946
                else
                  3773
            else
              if key < 16550149963964 then
                if key < 16550101649577 then
                  267
                else
                  149
              else
                if key < 16551583059734 then
                  1485
                else
                  445
      else
        if key < 16608116358208 then
          if key < 16565440475679 then
            if key < 16559624729320 then
              if key < 16552336058808 then
                if key < 16552336058805 then
                  719
                else
                  4188
              else
                if key < 16552336058809 then
                  4188
                else
                  4188
            else
              if key < 16560895227132 then
                if key < 16559711200485 then
                  2637
                else
                  2806
              else
                if key < 16564242942008 then
                  2223
                else
                  2021
          else
            if key < 16568892803336 then
              if key < 16567526311619 then
                if key < 16567296502921 then
                  2930
                else
                  1889
              else
                if key < 16567667038027 then
                  2389
                else
                  950
            else
              if key < 16604279157288 then
                if key < 16569252075915 then
                  908
                else
                  3464
              else
                if key < 16606293677691 then
                  503
                else
                  2403
        else
          if key < 16649433038632 then
            if key < 16642310989329 then
              if key < 16620303646580 then
                if key < 16612639967701 then
                  3150
                else
                  1192
              else
                if key < 16641021206440 then
                  3418
                else
                  994
            else
              if key < 16643472525214 then
                if key < 16642555357546 then
                  1254
                else
                  3716
              else
                if key < 16643929536482 then
                  1243
                else
                  3021
          else
            if key < 16694542299454 then
              if key < 16652571117861 then
                if key < 16651496260664 then
                  3224
                else
                  597
              else
                if key < 16661155799615 then
                  2378
                else
                  1560
            else
              if key < 16695038467704 then
                if key < 16694563727894 then
                  339
                else
                  2176
              else
                if key < 16696627045521 then
                  2863
                else
                  717
    else
      if key < 16818635814669 then
        if key < 16730724482230 then
          if key < 16719583322614 then
            if key < 16704269159170 then
              if key < 16704008569803 then
                if key < 16698572358023 then
                  1635
                else
                  3091
              else
                if key < 16704192444433 then
                  3169
                else
                  2505
            else
              if key < 16712430395988 then
                if key < 16711801508383 then
                  3046
                else
                  3181
              else
                if key < 16714890441133 then
                  3563
                else
                  1327
          else
            if key < 16727691052136 then
              if key < 16725076506738 then
                if key < 16721719680690 then
                  3974
                else
                  2472
              else
                if key < 16726461852397 then
                  819
                else
                  1798
            else
              if key < 16730186106392 then
                if key < 16728605384226 then
                  3337
                else
                  3474
              else
                if key < 16730198663485 then
                  168
                else
                  2343
        else
          if key < 16750569278691 then
            if key < 16737749247363 then
              if key < 16736497328809 then
                if key < 16732234549266 then
                  1957
                else
                  399
              else
                if key < 16736770759173 then
                  1511
                else
                  587
            else
              if key < 16738199560848 then
                if key < 16738174442691 then
                  2753
                else
                  230
              else
                if key < 16749479664551 then
                  2982
                else
                  3345
          else
            if key < 16751431962676 then
              if key < 16750690092080 then
                if key < 16750620730692 then
                  711
                else
                  3053
              else
                if key < 16750930808884 then
                  3500
                else
                  2963
            else
              if key < 16817721551288 then
                if key < 16817706790210 then
                  2967
                else
                  3804
              else
                if key < 16817838917428 then
                  4102
                else
                  2687
      else
        if key < 16832054369639 then
          if key < 16832052878457 then
            if key < 16820723740485 then
              if key < 16819973972472 then
                if key < 16819568616208 then
                  3725
                else
                  829
              else
                if key < 16820344595727 then
                  961
                else
                  373
            else
              if key < 16831399364239 then
                if key < 16820880306730 then
                  507
                else
                  2210
              else
                if key < 16832052866845 then
                  1673
                else
                  4329
          else
            if key < 16832053077009 then
              if key < 16832052962928 then
                if key < 16832052959742 then
                  4324
                else
                  4322
              else
                if key < 16832052987066 then
                  4321
                else
                  4325
            else
              if key < 16832054327088 then
                if key < 16832053928652 then
                  4333
                else
                  4318
              else
                if key < 16832054368611 then
                  4320
                else
                  4332
        else
          if key < 16832118386933 then
            if key < 16832054429105 then
              if key < 16832054380896 then
                if key < 16832054380536 then
                  4328
                else
                  4326
              else
                if key < 16832054389402 then
                  4330
                else
                  4323
            else
              if key < 16832054518490 then
                if key < 16832054517423 then
                  4331
                else
                  4327
              else
                if key < 16832054527710 then
                  4319
                else
                  4334
          else
            if key < 16835291369928 then
              if key < 16832748801984 then
                if key < 16832200238797 then
                  3316
                else
                  2615
              else
                if key < 16834440025664 then
                  2897
                else
                  992
            else
              if key < 16836409067472 then
                if key < 16835829351198 then
                  779
                else
                  3999
              else
                if key < 16838435730882 then
                  1112
                else
                  3078
  else
    if key < 16956643657733 then
      if key < 16890785572234 then
        if key < 16865044467729 then
          if key < 16844346430865 then
            if key < 16841690251636 then
              if key < 16840732996384 then
                if key < 16839036553663 then
                  2701
                else
                  1587
              else
                if key < 16841533871384 then
                  3145
                else
                  3937
            else
              if key < 16843389975235 then
                if key < 16842243051802 then
                  2862
                else
                  539
              else
                if key < 16843794836982 then
                  1401
                else
                  2011
          else
            if key < 16855235903413 then
              if key < 16852644664578 then
                if key < 16852507563666 then
                  3236
                else
                  1073
              else
                if key < 16855086748228 then
                  1258
                else
                  386
            else
              if key < 16857108175505 then
                if key < 16857098764163 then
                  2622
                else
                  3459
              else
                if key < 16865024633363 then
                  1804
                else
                  2492
        else
          if key < 16874066748236 then
            if key < 16869296069701 then
              if key < 16867448870582 then
                if key < 16866852659645 then
                  2255
                else
                  1370
              else
                if key < 16869175633682 then
                  3121
                else
                  3119
            else
              if key < 16872463247410 then
                if key < 16869554525207 then
                  794
                else
                  3378
              else
                if key < 16872820102227 then
                  751
                else
                  3625
          else
            if key < 16884903005083 then
              if key < 16874354918191 then
                if key < 16874289292277 then
                  2904
                else
                  174
              else
                if key < 16878854326964 then
                  2457
                else
                  1669
            else
              if key < 16888715444738 then
                if key < 16887396622020 then
                  1177
                else
                  2942
              else
                if key < 16890311120176 then
                  1478
                else
                  1615
      else
        if key < 16928280632147 then
          if key < 16910983525507 then
            if key < 16908185904102 then
              if key < 16893816768933 then
                if key < 16892364971184 then
                  2106
                else
                  1034
              else
                if key < 16903350364255 then
                  3060
                else
                  826
            else
              if key < 16910799738007 then
                if key < 16908963913676 then
                  2443
                else
                  2432
              else
                if key < 16910940579858 then
                  3568
                else
                  607
          else
            if key < 16921096059961 then
              if key < 16917062272835 then
                if key < 16916050427396 then
                  3794
                else
                  1791
              else
                if key < 16918256547614 then
                  216
                else
                  3040
            else
              if key < 16926839699816 then
                if key < 16924698396348 then
                  3125
                else
                  1456
              else
                if key < 16927256885095 then
                  2854
                else
                  1517
        else
          if key < 16956643657633 then
            if key < 16955844214133 then
              if key < 16948110766914 then
                if key < 16946635401363 then
                  561
                else
                  2818
              else
                if key < 16948626809604 then
                  3693
                else
                  3338
            else
              if key < 16956204149861 then
                if key < 16956038206523 then
                  3611
                else
                  894
              else
                if key < 16956556732276 then
                  3800
                else
                  4072
          else
            if key < 16956643657701 then
              if key < 16956643657639 then
                if key < 16956643657634 then
                  4223
                else
                  4223
              else
                if key < 16956643657646 then
                  4223
                else
                  4223
            else
              if key < 16956643657729 then
                if key < 16956643657726 then
                  4223
                else
                  4223
              else
                if key < 16956643657730 then
                  4223
                else
                  4223
    else
      if key < 17061598220207 then
        if key < 17026883474410 then
          if key < 17019428995536 then
            if key < 16963822706026 then
              if key < 16957821065861 then
                if key < 16956643657739 then
                  4223
                else
                  4223
              else
                if key < 16962308923546 then
                  2190
                else
                  1018
            else
              if key < 17004036948676 then
                if key < 17001178533040 then
                  435
                else
                  2430
              else
                if key < 17019178557703 then
                  252
                else
                  1217
          else
            if key < 17025222536007 then
              if key < 17021995834104 then
                if key < 17020039678334 then
                  1614
                else
                  3795
              else
                if key < 17023816534601 then
                  3374
                else
                  1195
            else
              if key < 17025968900258 then
                if key < 17025936667430 then
                  2547
                else
                  763
              else
                if key < 17026555784777 then
                  397
                else
                  548
        else
          if key < 17045684401732 then
            if key < 17037753468069 then
              if key < 17030971965444 then
                if key < 17026897842730 then
                  292
                else
                  4052
              else
                if key < 17035903686505 then
                  834
                else
                  3721
            else
              if key < 17038429968016 then
                if key < 17038349185103 then
                  2780
                else
                  2400
              else
                if key < 17040190982448 then
                  727
                else
                  2251
          else
            if key < 17054549106444 then
              if key < 17046463696211 then
                if key < 17045763419028 then
                  1250
                else
                  333
              else
                if key < 17053511401482 then
                  2462
                else
                  3176
            else
              if key < 17061203293989 then
                if key < 17057001354454 then
                  4114
                else
                  3203
              else
                if key < 17061247740139 then
                  3428
                else
                  3031
      else
        if key < 17259998870508 then
          if key < 17071963819332 then
            if key < 17064583157642 then
              if key < 17063516088636 then
                if key < 17062000805511 then
                  2539
                else
                  4176
              else
                if key < 17064132353348 then
                  3080
                else
                  1643
            else
              if key < 17064993832633 then
                if key < 17064908668338 then
                  1071
                else
                  2399
              else
                if key < 17069542730920 then
                  3952
                else
                  2793
          else
            if key < 17251378598777 then
              if key < 17075308856586 then
                if key < 17072335083415 then
                  2650
                else
                  1126
              else
                if key < 17078946415828 then
                  1289
                else
                  3166
            else
              if key < 17256624651382 then
                if key < 17251824818959 then
                  2005
                else
                  3215
              else
                if key < 17256935716690 then
                  1340
                else
                  2585
        else
          if key < 17276998388095 then
            if key < 17267547009083 then
              if key < 17267197972289 then
                if key < 17263456606664 then
                  2968
                else
                  3194
              else
                if key < 17267225433892 then
                  528
                else
                  2966
            else
              if key < 17275016353679 then
                if key < 17271053989660 then
                  3597
                else
                  2723
              else
                if key < 17275557253369 then
                  3539
                else
                  699
          else
            if key < 17278707790478 then
              if key < 17277911532367 then
                if key < 17277309225565 then
                  1373
                else
                  1750
              else
                if key < 17278532378638 then
                  1497
                else
                  831
            else
              if key < 17285805424742 then
                if key < 17285592602386 then
                  3656
                else
                  4181
              else
                if key < 17286507726946 then
                  1269
                else
                  2764

private def bucket21 (key : Nat) : Nat :=
  if key < 17513778724742 then
    if key < 17423674736463 then
      if key < 17366236791989 then
        if key < 17313040142009 then
          if key < 17305256159710 then
            if key < 17298677895758 then
              if key < 17290786924411 then
                if key < 17289952467361 then
                  3680
                else
                  3951
              else
                if key < 17294779030042 then
                  358
                else
                  3835
            else
              if key < 17299933258163 then
                if key < 17298795764733 then
                  465
                else
                  1827
              else
                if key < 17299977002703 then
                  2424
                else
                  966
          else
            if key < 17306862144148 then
              if key < 17306846790116 then
                if key < 17306183478464 then
                  2427
                else
                  1965
              else
                if key < 17306855032286 then
                  1091
                else
                  592
            else
              if key < 17312244802598 then
                if key < 17310389970857 then
                  1846
                else
                  2252
              else
                if key < 17313040142008 then
                  566
                else
                  4230
        else
          if key < 17313040142108 then
            if key < 17313040142076 then
              if key < 17313040142016 then
                if key < 17313040142014 then
                  4230
                else
                  4230
              else
                if key < 17313040142021 then
                  4230
                else
                  4230
            else
              if key < 17313040142104 then
                if key < 17313040142101 then
                  4230
                else
                  4230
              else
                if key < 17313040142105 then
                  4230
                else
                  4230
          else
            if key < 17314243822441 then
              if key < 17313872688242 then
                if key < 17313040142114 then
                  4230
                else
                  4230
              else
                if key < 17313937228570 then
                  2901
                else
                  1672
            else
              if key < 17328328013048 then
                if key < 17315166665135 then
                  1014
                else
                  3463
              else
                if key < 17329048137703 then
                  3090
                else
                  1361
      else
        if key < 17402129799096 then
          if key < 17369307247172 then
            if key < 17369307247153 then
              if key < 17369307247151 then
                if key < 17366507444896 then
                  3025
                else
                  1297
              else
                if key < 17369307247152 then
                  4214
                else
                  4214
            else
              if key < 17369307247170 then
                if key < 17369307247165 then
                  4214
                else
                  4214
              else
                if key < 17369307247171 then
                  4214
                else
                  4214
          else
            if key < 17381733158302 then
              if key < 17377541364182 then
                if key < 17374468860421 then
                  4214
                else
                  3035
              else
                if key < 17378084789886 then
                  1427
                else
                  4172
            else
              if key < 17383196692766 then
                if key < 17382010592794 then
                  990
                else
                  2304
              else
                if key < 17383661310663 then
                  2087
                else
                  4101
        else
          if key < 17420841061307 then
            if key < 17412582778321 then
              if key < 17409102877396 then
                if key < 17404622134923 then
                  2892
                else
                  332
              else
                if key < 17410946435664 then
                  2809
                else
                  2676
            else
              if key < 17415128700273 then
                if key < 17412689709726 then
                  145
                else
                  1041
              else
                if key < 17415253471333 then
                  4006
                else
                  3381
          else
            if key < 17422681963029 then
              if key < 17421180736105 then
                if key < 17421171267553 then
                  2561
                else
                  2215
              else
                if key < 17422261029917 then
                  938
                else
                  695
            else
              if key < 17423003639164 then
                if key < 17422944752988 then
                  3612
                else
                  1225
              else
                if key < 17423540403345 then
                  137
                else
                  1295
    else
      if key < 17497817898009 then
        if key < 17452469507458 then
          if key < 17442739536941 then
            if key < 17428455698239 then
              if key < 17427513394041 then
                if key < 17427509144107 then
                  3312
                else
                  1731
              else
                if key < 17427529946154 then
                  3451
                else
                  3700
            else
              if key < 17430610620148 then
                if key < 17429142151470 then
                  3467
                else
                  827
              else
                if key < 17438865065923 then
                  2587
                else
                  3297
          else
            if key < 17446547567567 then
              if key < 17445301447277 then
                if key < 17442838310269 then
                  2630
                else
                  1945
              else
                if key < 17446370174741 then
                  2484
                else
                  4008
            else
              if key < 17447369021214 then
                if key < 17446673967308 then
                  3739
                else
                  1451
              else
                if key < 17447374650271 then
                  2355
                else
                  916
        else
          if key < 17491827272113 then
            if key < 17488502777835 then
              if key < 17453263586395 then
                if key < 17453165184589 then
                  2829
                else
                  3529
              else
                if key < 17453536755977 then
                  1293
                else
                  2438
            else
              if key < 17489070560854 then
                if key < 17488601985432 then
                  1727
                else
                  3548
              else
                if key < 17490067446632 then
                  850
                else
                  205
          else
            if key < 17497817897573 then
              if key < 17497817897546 then
                if key < 17497817897542 then
                  1555
                else
                  4246
              else
                if key < 17497817897572 then
                  4246
                else
                  4246
            else
              if key < 17497817897609 then
                if key < 17497817897580 then
                  4246
                else
                  4246
              else
                if key < 17497817897882 then
                  4246
                else
                  4246
      else
        if key < 17513503550211 then
          if key < 17499779126630 then
            if key < 17497817898029 then
              if key < 17497817898023 then
                if key < 17497817898022 then
                  4246
                else
                  4246
              else
                if key < 17497817898026 then
                  4246
                else
                  4246
            else
              if key < 17497817898073 then
                if key < 17497817898070 then
                  4246
                else
                  4246
              else
                if key < 17497911397014 then
                  4246
                else
                  3521
          else
            if key < 17504161928471 then
              if key < 17503803449803 then
                if key < 17500638032576 then
                  2506
                else
                  947
              else
                if key < 17503890480921 then
                  1507
                else
                  2555
            else
              if key < 17513042529404 then
                if key < 17511422472296 then
                  422
                else
                  3678
              else
                if key < 17513350661351 then
                  152
                else
                  1443
        else
          if key < 17513503552616 then
            if key < 17513503550548 then
              if key < 17513503550365 then
                if key < 17513503550230 then
                  4261
                else
                  4256
              else
                if key < 17513503550404 then
                  4253
                else
                  4257
            else
              if key < 17513503552548 then
                if key < 17513503551910 then
                  4265
                else
                  4250
              else
                if key < 17513503552614 then
                  4252
                else
                  4264
          else
            if key < 17513503552711 then
              if key < 17513503552634 then
                if key < 17513503552633 then
                  4260
                else
                  4258
              else
                if key < 17513503552648 then
                  4262
                else
                  4255
            else
              if key < 17513503552854 then
                if key < 17513503552852 then
                  4263
                else
                  4259
              else
                if key < 17513503552869 then
                  4251
                else
                  4266
  else
    if key < 17763114209595 then
      if key < 17653708754852 then
        if key < 17610648020229 then
          if key < 17598350417051 then
            if key < 17583699777835 then
              if key < 17514457794742 then
                if key < 17514446139653 then
                  184
                else
                  2147
              else
                if key < 17581589579508 then
                  3399
                else
                  192
            else
              if key < 17595857534601 then
                if key < 17595631517722 then
                  853
                else
                  2138
              else
                if key < 17595870227136 then
                  443
                else
                  1761
          else
            if key < 17599815173860 then
              if key < 17598710501738 then
                if key < 17598690974095 then
                  3582
                else
                  1063
              else
                if key < 17599264782922 then
                  3191
                else
                  2154
            else
              if key < 17601817938546 then
                if key < 17601432385117 then
                  4056
                else
                  3469
              else
                if key < 17610064802607 then
                  876
                else
                  884
        else
          if key < 17632063897463 then
            if key < 17618333419319 then
              if key < 17613641865914 then
                if key < 17610877306757 then
                  601
                else
                  2779
              else
                if key < 17618141539445 then
                  2418
                else
                  2782
            else
              if key < 17627767725191 then
                if key < 17620475440084 then
                  1832
                else
                  3271
              else
                if key < 17632002621690 then
                  1469
                else
                  470
          else
            if key < 17636453795073 then
              if key < 17634986947072 then
                if key < 17632400163666 then
                  357
                else
                  3289
              else
                if key < 17635580832632 then
                  239
                else
                  1044
            else
              if key < 17652118404864 then
                if key < 17649063412791 then
                  2236
                else
                  3371
              else
                if key < 17652317553483 then
                  2083
                else
                  173
      else
        if key < 17691372681940 then
          if key < 17667888486527 then
            if key < 17665480720507 then
              if key < 17656330240065 then
                if key < 17655190854758 then
                  4152
                else
                  1905
              else
                if key < 17664934910866 then
                  1890
                else
                  2414
            else
              if key < 17665601864722 then
                if key < 17665597865764 then
                  616
                else
                  696
              else
                if key < 17666471424619 then
                  1817
                else
                  2725
          else
            if key < 17682449309102 then
              if key < 17678982584084 then
                if key < 17671921715044 then
                  3024
                else
                  3508
              else
                if key < 17680896668271 then
                  1589
                else
                  1509
            else
              if key < 17683973529227 then
                if key < 17683797954151 then
                  2571
                else
                  1144
              else
                if key < 17685893865272 then
                  282
                else
                  1218
        else
          if key < 17714413334759 then
            if key < 17711319556680 then
              if key < 17710340685765 then
                if key < 17709172024508 then
                  1932
                else
                  3247
              else
                if key < 17710519288642 then
                  673
                else
                  2876
            else
              if key < 17711439869447 then
                if key < 17711439769184 then
                  3217
                else
                  202
              else
                if key < 17711753696507 then
                  4037
                else
                  2377
          else
            if key < 17727264522976 then
              if key < 17720563135567 then
                if key < 17720437283235 then
                  1930
                else
                  4053
              else
                if key < 17724899165145 then
                  3975
                else
                  1991
            else
              if key < 17728412241832 then
                if key < 17728103695759 then
                  2972
                else
                  2562
              else
                if key < 17762650841040 then
                  976
                else
                  433
    else
      if key < 17807876491820 then
        if key < 17805003481807 then
          if key < 17780926418414 then
            if key < 17767730220848 then
              if key < 17764803649305 then
                if key < 17764686670395 then
                  2497
                else
                  3376
              else
                if key < 17767722427888 then
                  180
                else
                  1231
            else
              if key < 17771466383347 then
                if key < 17771126022390 then
                  2208
                else
                  3711
              else
                if key < 17772449365828 then
                  2905
                else
                  788
          else
            if key < 17795794013890 then
              if key < 17793816157297 then
                if key < 17785910069710 then
                  3814
                else
                  1013
              else
                if key < 17793841182742 then
                  1084
                else
                  1413
            else
              if key < 17796124548666 then
                if key < 17795863719915 then
                  3579
                else
                  2405
              else
                if key < 17797093329617 then
                  2295
                else
                  3084
        else
          if key < 17807876491359 then
            if key < 17807876491296 then
              if key < 17807875719708 then
                if key < 17805940386042 then
                  508
                else
                  4031
              else
                if key < 17807876491292 then
                  189
                else
                  4234
            else
              if key < 17807876491323 then
                if key < 17807876491322 then
                  4234
                else
                  4234
              else
                if key < 17807876491330 then
                  4234
                else
                  4234
          else
            if key < 17807876491773 then
              if key < 17807876491759 then
                if key < 17807876491632 then
                  4234
                else
                  4234
              else
                if key < 17807876491772 then
                  4234
                else
                  4234
            else
              if key < 17807876491779 then
                if key < 17807876491776 then
                  4234
                else
                  4234
              else
                if key < 17807876491792 then
                  4234
                else
                  4234
      else
        if key < 17828748231491 then
          if key < 17827840294139 then
            if key < 17825139722441 then
              if key < 17809372127927 then
                if key < 17807876491823 then
                  4234
                else
                  4234
              else
                if key < 17823614543213 then
                  476
                else
                  1568
            else
              if key < 17825736024857 then
                if key < 17825545059734 then
                  3284
                else
                  1363
              else
                if key < 17826566141923 then
                  2686
                else
                  855
          else
            if key < 17828748220578 then
              if key < 17828748219902 then
                if key < 17828748219809 then
                  2476
                else
                  4278
              else
                if key < 17828748220552 then
                  4273
                else
                  4271
            else
              if key < 17828748221491 then
                if key < 17828748220771 then
                  4270
                else
                  4274
              else
                if key < 17828748228304 then
                  4282
                else
                  4267
        else
          if key < 17828748233022 then
            if key < 17828748231922 then
              if key < 17828748231832 then
                if key < 17828748231823 then
                  4269
                else
                  4281
              else
                if key < 17828748231919 then
                  4277
                else
                  4275
            else
              if key < 17828748232307 then
                if key < 17828748231990 then
                  4279
                else
                  4272
              else
                if key < 17828748233014 then
                  4280
                else
                  4276
          else
            if key < 17831844028486 then
              if key < 17831085706603 then
                if key < 17828748233096 then
                  4268
                else
                  4283
              else
                if key < 17831770754913 then
                  3555
                else
                  3460
            else
              if key < 17841527083896 then
                if key < 17841009856008 then
                  2127
                else
                  825
              else
                if key < 17844180978395 then
                  2674
                else
                  3792

private def bucket22 (key : Nat) : Nat :=
  if key < 17980213349117 then
    if key < 17880685387230 then
      if key < 17866743990770 then
        if key < 17862260483097 then
          if key < 17862260201323 then
            if key < 17859709833363 then
              if key < 17859673568976 then
                1884
              else
                1002
            else
              if key < 17862260182744 then
                3942
              else
                if key < 17862260185066 then
                  4312
                else
                  4307
          else
            if key < 17862260224776 then
              if key < 17862260201960 then
                4305
              else
                if key < 17862260206788 then
                  4304
                else
                  4308
            else
              if key < 17862260395105 then
                4316
              else
                if key < 17862260474792 then
                  4301
                else
                  4303
        else
          if key < 17862260495196 then
            if key < 17862260485482 then
              if key < 17862260483302 then
                4315
              else
                4311
            else
              if key < 17862260485554 then
                4309
              else
                if key < 17862260487255 then
                  4313
                else
                  4306
          else
            if key < 17862260514917 then
              if key < 17862260512859 then
                4314
              else
                if key < 17862260513073 then
                  4310
                else
                  4302
            else
              if key < 17864536744426 then
                4317
              else
                if key < 17866354548369 then
                  1805
                else
                  242
      else
        if key < 17878921413198 then
          if key < 17876056088701 then
            if key < 17869001596735 then
              if key < 17867301391847 then
                714
              else
                2298
            else
              if key < 17869220329615 then
                1739
              else
                if key < 17870286740954 then
                  1545
                else
                  360
          else
            if key < 17878921413167 then
              if key < 17876126534194 then
                621
              else
                if key < 17877778947022 then
                  1745
                else
                  2540
            else
              if key < 17878921413171 then
                4238
              else
                if key < 17878921413197 then
                  4238
                else
                  4238
        else
          if key < 17878921413648 then
            if key < 17878921413507 then
              if key < 17878921413205 then
                4238
              else
                if key < 17878921413234 then
                  4238
                else
                  4238
            else
              if key < 17878921413634 then
                4238
              else
                if key < 17878921413647 then
                  4238
                else
                  4238
          else
            if key < 17878921413695 then
              if key < 17878921413651 then
                4238
              else
                if key < 17878921413667 then
                  4238
                else
                  4238
            else
              if key < 17878921413698 then
                4238
              else
                if key < 17879266940819 then
                  4238
                else
                  4120
    else
      if key < 17954605006917 then
        if key < 17907370744933 then
          if key < 17899239017455 then
            if key < 17880806316948 then
              if key < 17880697679233 then
                3229
              else
                3671
            else
              if key < 17887067155354 then
                2079
              else
                if key < 17888968147422 then
                  2368
                else
                  2791
          else
            if key < 17904195587913 then
              if key < 17899251595673 then
                2717
              else
                if key < 17900518293470 then
                  981
                else
                  2787
            else
              if key < 17904207296180 then
                1769
              else
                if key < 17904989368946 then
                  3356
                else
                  1934
        else
          if key < 17947647104772 then
            if key < 17911776130577 then
              if key < 17909503258329 then
                2525
              else
                if key < 17911148176665 then
                  3380
                else
                  264
            else
              if key < 17946383856845 then
                3016
              else
                if key < 17946430981028 then
                  2109
                else
                  3815
          else
            if key < 17951023227894 then
              if key < 17947732858644 then
                2135
              else
                if key < 17949871916142 then
                  708
                else
                  2339
            else
              if key < 17951582924740 then
                378
              else
                if key < 17952957603360 then
                  612
                else
                  3532
      else
        if key < 17954605007417 then
          if key < 17954605006984 then
            if key < 17954605006947 then
              if key < 17954605006921 then
                4235
              else
                4235
            else
              if key < 17954605006948 then
                4235
              else
                if key < 17954605006955 then
                  4235
                else
                  4235
          else
            if key < 17954605007398 then
              if key < 17954605007257 then
                4235
              else
                if key < 17954605007397 then
                  4235
                else
                  4235
            else
              if key < 17954605007401 then
                4235
              else
                if key < 17954605007404 then
                  4235
                else
                  4235
        else
          if key < 17956071040485 then
            if key < 17955206423722 then
              if key < 17954605007445 then
                4235
              else
                if key < 17954605007448 then
                  4235
                else
                  4235
            else
              if key < 17955555033795 then
                3092
              else
                if key < 17956040784942 then
                  2245
                else
                  337
          else
            if key < 17978387026345 then
              if key < 17970657508235 then
                3106
              else
                if key < 17970692514297 then
                  1983
                else
                  1072
            else
              if key < 17978713800527 then
                1541
              else
                if key < 17978975536609 then
                  3930
                else
                  1685
  else
    if key < 18209992411047 then
      if key < 17987439639346 then
        if key < 17987439627741 then
          if key < 17985978667434 then
            if key < 17981610219491 then
              if key < 17980562804291 then
                3260
              else
                2589
            else
              if key < 17982008677527 then
                2290
              else
                if key < 17985063820903 then
                  1831
                else
                  2048
          else
            if key < 17987439626152 then
              if key < 17987348993048 then
                3173
              else
                if key < 17987439626059 then
                  456
                else
                  4278
            else
              if key < 17987439626802 then
                4273
              else
                if key < 17987439627021 then
                  4271
                else
                  4274
        else
          if key < 17987439638169 then
            if key < 17987439637741 then
              if key < 17987439634554 then
                4282
              else
                4267
            else
              if key < 17987439638073 then
                4269
              else
                if key < 17987439638082 then
                  4281
                else
                  4277
          else
            if key < 17987439638557 then
              if key < 17987439638172 then
                4275
              else
                if key < 17987439638240 then
                  4279
                else
                  4272
            else
              if key < 17987439639264 then
                4280
              else
                if key < 17987439639272 then
                  4276
                else
                  4268
      else
        if key < 18178129225401 then
          if key < 17998421997288 then
            if key < 17995536650952 then
              if key < 17989272829476 then
                4283
              else
                3377
            else
              if key < 17998177525915 then
                3741
              else
                if key < 17998208236928 then
                  2610
                else
                  3843
          else
            if key < 18172325931539 then
              if key < 18168862588665 then
                1270
              else
                if key < 18169449520808 then
                  3712
                else
                  907
            else
              if key < 18174290348869 then
                1628
              else
                if key < 18178024067794 then
                  2661
                else
                  948
        else
          if key < 18201996373170 then
            if key < 18185013326636 then
              if key < 18181810089273 then
                3894
              else
                if key < 18184395846638 then
                  929
                else
                  232
            else
              if key < 18193778723164 then
                2364
              else
                if key < 18201762154234 then
                  3379
                else
                  971
          else
            if key < 18207327430961 then
              if key < 18204849270394 then
                2924
              else
                if key < 18206405417007 then
                  1321
                else
                  3586
            else
              if key < 18209364016355 then
                328
              else
                if key < 18209675653565 then
                  186
                else
                  685
    else
      if key < 18221359215354 then
        if key < 18220889594958 then
          if key < 18220889537013 then
            if key < 18217067315027 then
              if key < 18211859168982 then
                2603
              else
                2369
            else
              if key < 18217664700382 then
                1477
              else
                if key < 18220889536548 then
                  2933
                else
                  4295
          else
            if key < 18220889541357 then
              if key < 18220889540264 then
                4290
              else
                if key < 18220889540392 then
                  4288
                else
                  4287
            else
              if key < 18220889544955 then
                4291
              else
                if key < 18220889579021 then
                  4299
                else
                  4284
        else
          if key < 18220889599039 then
            if key < 18220889597096 then
              if key < 18220889596619 then
                4286
              else
                if key < 18220889596660 then
                  4298
                else
                  4294
            else
              if key < 18220889597110 then
                4292
              else
                if key < 18220889597451 then
                  4296
                else
                  4289
          else
            if key < 18220889602983 then
              if key < 18220889602571 then
                4297
              else
                if key < 18220889602614 then
                  4293
                else
                  4285
            else
              if key < 18221019076672 then
                4300
              else
                if key < 18221343020884 then
                  745
                else
                  1367
      else
        if key < 18230057331480 then
          if key < 18225841190440 then
            if key < 18222389602883 then
              if key < 18222305376698 then
                1977
              else
                3087
            else
              if key < 18224039411395 then
                3344
              else
                if key < 18225552494259 then
                  3534
                else
                  3304
          else
            if key < 18228374564183 then
              if key < 18225869691166 then
                3577
              else
                if key < 18227768899822 then
                  4038
                else
                  218
            else
              if key < 18228669653266 then
                1183
              else
                if key < 18229434797944 then
                  514
                else
                  1216
        else
          if key < 18244454272577 then
            if key < 18238723883169 then
              if key < 18230207175180 then
                2997
              else
                if key < 18238007376695 then
                  3918
                else
                  2934
            else
              if key < 18242586176291 then
                1463
              else
                if key < 18244217560728 then
                  3001
                else
                  3347
          else
            if key < 18244831846680 then
              if key < 18244525211994 then
                2181
              else
                if key < 18244745649804 then
                  1191
                else
                  3433
            else
              if key < 18248064320766 then
                2553
              else
                if key < 18248141448329 then
                  3644
                else
                  1409

def decodeKey (key : Nat) : Nat :=
  if key < 8978738697171 then
    if key < 4283844603384 then
      if key < 2150493486176 then
        if key < 1416596394020 then
          bucket0 key
        else
          bucket1 key
      else
        if key < 2967059887635 then
          bucket2 key
        else
          if key < 3502889227930 then
            bucket3 key
          else
            bucket4 key
    else
      if key < 6948501612230 then
        if key < 5628561649670 then
          bucket5 key
        else
          if key < 6267161786055 then
            bucket6 key
          else
            bucket7 key
      else
        if key < 7405618267008 then
          bucket8 key
        else
          if key < 8273107274273 then
            bucket9 key
          else
            bucket10 key
  else
    if key < 13608619695809 then
      if key < 11767859534859 then
        if key < 10207102808994 then
          bucket11 key
        else
          if key < 10904647504580 then
            bucket12 key
          else
            bucket13 key
      else
        if key < 12350076733097 then
          bucket14 key
        else
          if key < 13017841350552 then
            bucket15 key
          else
            bucket16 key
    else
      if key < 16511905221660 then
        if key < 14929920227169 then
          bucket17 key
        else
          if key < 15802381045596 then
            bucket18 key
          else
            bucket19 key
      else
        if key < 17289019862361 then
          bucket20 key
        else
          if key < 17859585487084 then
            bucket21 key
          else
            bucket22 key

def checked (a b : Fin 17) : Bool :=
  (List.range 256).all (fun phase => decodeKey (key a b phase) == label a b phase)

end Tangrams.ConcreteWindow17
