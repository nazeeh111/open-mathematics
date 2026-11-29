import Upper

namespace Tangrams.ConcreteWindow

def rowValue (a : Fin 11) : Nat :=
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
  5363950489464624373232807564001344552734554983508496537363065134072965949365132188408621448285618630681763873492451827541976630947968961782685484874528946438370014125529240378522

def code (a : Fin 11) (i : Nat) : Nat :=
  rowValue a / 5 ^ (255 - i) % 5

def next (phase : Nat) : Bool := decide (250 ≤ phase)

def key (a b : Fin 11) (phase : Nat) : Nat :=
  (List.range 19).foldl (fun total j =>
    5 * total + Upper.ReadWindow code a b phase j) 0

def label (a b : Fin 11) (phase : Nat) : Nat :=
  11 * phase + (Upper.Decode next phase a b).val

private def bucket0 (key : Nat) : Nat :=
  if key < 1346283444242 then
    if key < 1184658958455 then
      if key < 902308899013 then
        if key < 882650093058 then
          if key < 849553940830 then
            if key < 842826516847 then
              if key < 829273716959 then
                if key < 829012860363 then
                  2678
                else
                  1022
              else
                if key < 829807689235 then
                  1761
                else
                  714
            else
              if key < 847627416642 then
                if key < 843073883654 then
                  1975
                else
                  1060
              else
                if key < 849196147991 then
                  1353
                else
                  2433
          else
            if key < 879405809558 then
              if key < 864127091580 then
                if key < 861282115347 then
                  148
                else
                  488
              else
                if key < 868149636191 then
                  474
                else
                  2394
            else
              if key < 881117821430 then
                if key < 879481674434 then
                  525
                else
                  1467
              else
                if key < 882346752103 then
                  602
                else
                  1775
        else
          if key < 895034694448 then
            if key < 888890301664 then
              if key < 887884887098 then
                if key < 887732681515 then
                  647
                else
                  327
              else
                if key < 888783480863 then
                  2058
                else
                  1905
            else
              if key < 895034694421 then
                if key < 888934192596 then
                  616
                else
                  403
              else
                if key < 895034694447 then
                  2748
                else
                  2748
          else
            if key < 895034694898 then
              if key < 895034694757 then
                if key < 895034694455 then
                  2748
                else
                  2748
              else
                if key < 895034694884 then
                  2748
                else
                  2748
            else
              if key < 895034694904 then
                if key < 895034694901 then
                  2748
                else
                  2748
              else
                if key < 895034694945 then
                  2748
                else
                  2748
      else
        if key < 1118369995551 then
          if key < 1078334616834 then
            if key < 905594205352 then
              if key < 905308449514 then
                if key < 902559209184 then
                  575
                else
                  1800
              else
                if key < 905540570904 then
                  1452
                else
                  2093
            else
              if key < 1075275511933 then
                if key < 1075275511930 then
                  1344
                else
                  2715
              else
                if key < 1075275511934 then
                  2715
                else
                  2715
          else
            if key < 1100640395477 then
              if key < 1093863744095 then
                if key < 1084185303484 then
                  2077
                else
                  355
              else
                if key < 1100529573073 then
                  99
                else
                  844
            else
              if key < 1100965946547 then
                if key < 1100841138951 then
                  2692
                else
                  397
              else
                if key < 1117641039411 then
                  576
                else
                  679
        else
          if key < 1169515966022 then
            if key < 1124946997416 then
              if key < 1124098520585 then
                if key < 1122089001011 then
                  2632
                else
                  2134
              else
                if key < 1124342427146 then
                  962
                else
                  200
            else
              if key < 1163275830660 then
                if key < 1161428816066 then
                  1173
                else
                  800
              else
                if key < 1168284887232 then
                  2550
                else
                  1107
          else
            if key < 1184624774802 then
              if key < 1174147291823 then
                if key < 1171303166847 then
                  266
                else
                  1737
              else
                if key < 1184622742679 then
                  2114
                else
                  6
            else
              if key < 1184625457911 then
                if key < 1184624854472 then
                  4
                else
                  3
              else
                if key < 1184648997558 then
                  7
                else
                  0
    else
      if key < 1253432357211 then
        if key < 1202801869184 then
          if key < 1186658649763 then
            if key < 1184663716836 then
              if key < 1184660294670 then
                if key < 1184660022240 then
                  2
                else
                  10
              else
                if key < 1184660516320 then
                  8
                else
                  5
            else
              if key < 1185475358232 then
                if key < 1184663743514 then
                  9
                else
                  1
              else
                if key < 1186260454584 then
                  888
                else
                  2168
          else
            if key < 1198891087086 then
              if key < 1194368036315 then
                if key < 1193028142359 then
                  1977
                else
                  1232
              else
                if key < 1196766185680 then
                  1032
                else
                  552
            else
              if key < 1200980165240 then
                if key < 1200325459178 then
                  809
                else
                  251
              else
                if key < 1202020830861 then
                  2007
                else
                  1899
        else
          if key < 1213885978542 then
            if key < 1210578246308 then
              if key < 1206570131528 then
                if key < 1206252818153 then
                  2556
                else
                  309
              else
                if key < 1210578246305 then
                  1165
                else
                  2707
            else
              if key < 1211067247148 then
                if key < 1210578246309 then
                  2707
                else
                  2707
              else
                if key < 1211714209704 then
                  1094
                else
                  1484
          else
            if key < 1242204958389 then
              if key < 1238026080547 then
                if key < 1235177916355 then
                  854
                else
                  2277
              else
                if key < 1241740498197 then
                  1458
                else
                  2204
            else
              if key < 1244301422857 then
                if key < 1242596902755 then
                  1035
                else
                  471
              else
                if key < 1253401315476 then
                  666
                else
                  435
      else
        if key < 1279217361360 then
          if key < 1254739360855 then
            if key < 1254739360766 then
              if key < 1254739360759 then
                if key < 1253751025704 then
                  885
                else
                  1290
              else
                if key < 1254739360764 then
                  2736
                else
                  2736
            else
              if key < 1254739360851 then
                if key < 1254739360826 then
                  2736
                else
                  2736
              else
                if key < 1254739360854 then
                  2736
                else
                  2736
          else
            if key < 1276992642634 then
              if key < 1254770093042 then
                if key < 1254739360864 then
                  2736
                else
                  2736
              else
                if key < 1268171658173 then
                  302
                else
                  472
            else
              if key < 1277422807413 then
                if key < 1277088805515 then
                  304
                else
                  713
              else
                if key < 1279034561222 then
                  2110
                else
                  2611
        else
          if key < 1305193799632 then
            if key < 1291666362295 then
              if key < 1287066760053 then
                if key < 1279949591179 then
                  2235
                else
                  1409
              else
                if key < 1290497017770 then
                  332
                else
                  1895
            else
              if key < 1293527468051 then
                if key < 1291959330711 then
                  862
                else
                  2335
              else
                if key < 1302034330288 then
                  744
                else
                  924
          else
            if key < 1309409927698 then
              if key < 1308209917391 then
                if key < 1305283814641 then
                  2650
                else
                  933
              else
                if key < 1309402205197 then
                  959
                else
                  2515
            else
              if key < 1345624081073 then
                if key < 1344194053319 then
                  2441
                else
                  2014
              else
                if key < 1346090399472 then
                  2267
                else
                  2100
  else
    if key < 1491961552895 then
      if key < 1416966161319 then
        if key < 1391020266304 then
          if key < 1362882719926 then
            if key < 1355262916779 then
              if key < 1351761451207 then
                if key < 1349724906970 then
                  993
                else
                  1324
              else
                if key < 1352107308948 then
                  118
                else
                  584
            else
              if key < 1356910876202 then
                if key < 1356863442426 then
                  592
                else
                  2424
              else
                if key < 1359214622828 then
                  226
                else
                  1051
          else
            if key < 1382283803789 then
              if key < 1363936689703 then
                if key < 1362950536347 then
                  479
                else
                  2437
              else
                if key < 1380204032357 then
                  1112
                else
                  441
            else
              if key < 1389317651309 then
                if key < 1389250818419 then
                  929
                else
                  2508
              else
                if key < 1390530522605 then
                  1356
                else
                  2116
        else
          if key < 1407686153401 then
            if key < 1405569618382 then
              if key < 1401625690864 then
                if key < 1396705395485 then
                  1618
                else
                  1845
              else
                if key < 1402487918538 then
                  2057
                else
                  2316
            else
              if key < 1407320572227 then
                if key < 1407052427432 then
                  2648
                else
                  94
              else
                if key < 1407414927767 then
                  2095
                else
                  1826
          else
            if key < 1407686153420 then
              if key < 1407686153403 then
                if key < 1407686153402 then
                  2727
                else
                  2727
              else
                if key < 1407686153415 then
                  2727
                else
                  2727
            else
              if key < 1407686153422 then
                if key < 1407686153421 then
                  2727
                else
                  2727
              else
                if key < 1416596394020 then
                  2727
                else
                  2574
      else
        if key < 1467365373934 then
          if key < 1424055886167 then
            if key < 1421369940055 then
              if key < 1420075915404 then
                if key < 1420030208051 then
                  1382
                else
                  1689
              else
                if key < 1421368778722 then
                  480
                else
                  2195
            else
              if key < 1422626241604 then
                if key < 1421647565855 then
                  206
                else
                  2573
              else
                if key < 1422958235519 then
                  643
                else
                  1702
          else
            if key < 1438692123882 then
              if key < 1436195427694 then
                if key < 1425557072152 then
                  838
                else
                  1876
              else
                if key < 1436317054151 then
                  1063
                else
                  622
            else
              if key < 1458208779457 then
                if key < 1454891283714 then
                  1958
                else
                  1163
              else
                if key < 1460039988886 then
                  620
                else
                  2211
        else
          if key < 1478096309652 then
            if key < 1470291371291 then
              if key < 1468397604927 then
                if key < 1468050162132 then
                  369
                else
                  931
              else
                if key < 1469192662727 then
                  1428
                else
                  1202
            else
              if key < 1475254481913 then
                if key < 1474375855913 then
                  720
                else
                  637
              else
                if key < 1478096309651 then
                  101
                else
                  2722
          else
            if key < 1478096309671 then
              if key < 1478096309665 then
                if key < 1478096309653 then
                  2722
                else
                  2722
              else
                if key < 1478096309670 then
                  2722
                else
                  2722
            else
              if key < 1478171705802 then
                if key < 1478096309672 then
                  2722
                else
                  2722
              else
                if key < 1491009939294 then
                  1325
                else
                  607
    else
      if key < 1669778423259 then
        if key < 1629136401203 then
          if key < 1578090258835 then
            if key < 1561123619107 then
              if key < 1559591966923 then
                if key < 1492732726992 then
                  2118
                else
                  1631
              else
                if key < 1559784002915 then
                  1953
                else
                  1331
            else
              if key < 1573990981017 then
                if key < 1561434518316 then
                  580
                else
                  594
              else
                if key < 1576014958869 then
                  2534
                else
                  413
          else
            if key < 1584690561101 then
              if key < 1581747122069 then
                if key < 1581451612302 then
                  911
                else
                  1334
              else
                if key < 1584074557598 then
                  1823
                else
                  1141
            else
              if key < 1618838689920 then
                if key < 1585002758636 then
                  698
                else
                  2700
              else
                if key < 1623922541288 then
                  481
                else
                  2652
        else
          if key < 1652297954514 then
            if key < 1650861100976 then
              if key < 1646014899416 then
                if key < 1630021637054 then
                  1600
                else
                  497
              else
                if key < 1650547494816 then
                  1125
                else
                  2608
            else
              if key < 1651835180960 then
                if key < 1651741750676 then
                  1588
                else
                  2535
              else
                if key < 1652297954509 then
                  1044
                else
                  2728
          else
            if key < 1652297954605 then
              if key < 1652297954601 then
                if key < 1652297954516 then
                  2728
                else
                  2728
              else
                if key < 1652297954604 then
                  2728
                else
                  2728
            else
              if key < 1658356595853 then
                if key < 1652297954614 then
                  2728
                else
                  2728
              else
                if key < 1660633677696 then
                  1783
                else
                  2063
      else
        if key < 1696418155557 then
          if key < 1671649779972 then
            if key < 1669778423351 then
              if key < 1669778423266 then
                if key < 1669778423264 then
                  2731
                else
                  2731
              else
                if key < 1669778423326 then
                  2731
                else
                  2731
            else
              if key < 1669778423355 then
                if key < 1669778423354 then
                  2731
                else
                  2731
              else
                if key < 1669778423364 then
                  2731
                else
                  2731
          else
            if key < 1691751866296 then
              if key < 1688504957619 then
                if key < 1671705902763 then
                  1248
                else
                  736
              else
                if key < 1689723216294 then
                  269
                else
                  61
            else
              if key < 1696073600698 then
                if key < 1695989872914 then
                  2030
                else
                  717
              else
                if key < 1696322569742 then
                  59
                else
                  58
        else
          if key < 1760418268269 then
            if key < 1699417395707 then
              if key < 1697925993164 then
                if key < 1697910805553 then
                  191
                else
                  373
              else
                if key < 1698208315917 then
                  1319
                else
                  62
            else
              if key < 1743841610336 then
                if key < 1701822431394 then
                  836
                else
                  371
              else
                if key < 1745098455704 then
                  1971
                else
                  495
          else
            if key < 1777153934701 then
              if key < 1771769713240 then
                if key < 1764198366585 then
                  1852
                else
                  1720
              else
                if key < 1776622177755 then
                  55
                else
                  1276
            else
              if key < 1777252782452 then
                if key < 1777251498964 then
                  2387
                else
                  165
              else
                if key < 1779642321301 then
                  1285
                else
                  1788

private def bucket1 (key : Nat) : Nat :=
  if key < 2423474783052 then
    if key < 2160126028484 then
      if key < 2007621737267 then
        if key < 1814773590355 then
          if key < 1802897516546 then
            if key < 1795491082633 then
              if key < 1782796067077 then
                if key < 1781652233367 then
                  2337
                else
                  2311
              else
                if key < 1784134128476 then
                  2282
                else
                  216
            else
              if key < 1796950920669 then
                if key < 1796310900667 then
                  1282
                else
                  2170
              else
                if key < 1798201358235 then
                  2102
                else
                  1522
          else
            if key < 1809348919445 then
              if key < 1807073188664 then
                if key < 1806221846542 then
                  57
                else
                  65
              else
                if key < 1807765846733 then
                  63
                else
                  60
            else
              if key < 1811005168898 then
                if key < 1810769885329 then
                  2310
                else
                  2263
              else
                if key < 1813009508214 then
                  1190
                else
                  1706
        else
          if key < 1824296154101 then
            if key < 1817850825988 then
              if key < 1817754368360 then
                if key < 1814903189726 then
                  1521
                else
                  2629
              else
                if key < 1817767459101 then
                  1701
                else
                  64
            else
              if key < 1821120962914 then
                if key < 1819926391347 then
                  56
                else
                  1632
              else
                if key < 1821700455244 then
                  2209
                else
                  2141
          else
            if key < 1997176593055 then
              if key < 1992948784770 then
                if key < 1990863051798 then
                  301
                else
                  1767
              else
                if key < 1994975349277 then
                  2517
                else
                  2541
            else
              if key < 2003360763227 then
                if key < 2003329460558 then
                  1997
                else
                  1389
              else
                if key < 2004007582910 then
                  1082
                else
                  975
      else
        if key < 2112495776138 then
          if key < 2041856780203 then
            if key < 2027396051816 then
              if key < 2008916615332 then
                if key < 2008758638701 then
                  1197
                else
                  388
              else
                if key < 2027299201298 then
                  1638
                else
                  1160
            else
              if key < 2037852374021 then
                if key < 2030135008347 then
                  138
                else
                  2469
              else
                if key < 2041420561798 then
                  2601
                else
                  1758
          else
            if key < 2069479545422 then
              if key < 2049646709015 then
                if key < 2043340968052 then
                  1416
                else
                  1858
              else
                if key < 2054617272390 then
                  927
                else
                  912
            else
              if key < 2073101233047 then
                if key < 2069522545802 then
                  1429
                else
                  2045
              else
                if key < 2111411889705 then
                  2144
                else
                  253
        else
          if key < 2143341942290 then
            if key < 2119818544797 then
              if key < 2117199087948 then
                if key < 2112691623319 then
                  751
                else
                  2043
              else
                if key < 2118577399402 then
                  1375
                else
                  857
            else
              if key < 2123030901351 then
                if key < 2122092045952 then
                  2153
                else
                  1242
              else
                if key < 2123270872172 then
                  806
                else
                  1547
          else
            if key < 2148903065210 then
              if key < 2146563799648 then
                if key < 2145038196322 then
                  370
                else
                  543
              else
                if key < 2147344475297 then
                  829
                else
                  2475
            else
              if key < 2154938372584 then
                if key < 2150492837286 then
                  1108
                else
                  2249
              else
                if key < 2156417371667 then
                  2149
                else
                  2455
    else
      if key < 2208772309586 then
        if key < 2195405883957 then
          if key < 2187327997230 then
            if key < 2180250112694 then
              if key < 2165369443420 then
                if key < 2165362192639 then
                  2232
                else
                  170
              else
                if key < 2168999910759 then
                  1491
                else
                  1782
            else
              if key < 2184488129940 then
                if key < 2183084075386 then
                  734
                else
                  1795
              else
                if key < 2185490505720 then
                  177
                else
                  1269
          else
            if key < 2193743988070 then
              if key < 2190384504958 then
                if key < 2187942228639 then
                  1628
                else
                  267
              else
                if key < 2191581120551 then
                  750
                else
                  2386
            else
              if key < 2194881966519 then
                if key < 2193754213798 then
                  443
                else
                  1037
              else
                if key < 2194986548335 then
                  509
                else
                  2139
        else
          if key < 2199161081035 then
            if key < 2199161024767 then
              if key < 2199161021388 then
                if key < 2195903735477 then
                  130
                else
                  1957
              else
                if key < 2199161024639 then
                  2778
                else
                  2776
            else
              if key < 2199161063396 then
                if key < 2199161025732 then
                  2775
                else
                  2779
              else
                if key < 2199161079333 then
                  2772
                else
                  2774
          else
            if key < 2199335268948 then
              if key < 2199161086946 then
                if key < 2199161081826 then
                  2782
                else
                  2777
              else
                if key < 2199161086989 then
                  2781
                else
                  2773
            else
              if key < 2203803336926 then
                if key < 2200850477941 then
                  700
                else
                  92
              else
                if key < 2208475252983 then
                  2369
                else
                  1531
      else
        if key < 2338487979302 then
          if key < 2241361592464 then
            if key < 2231971608389 then
              if key < 2218368698353 then
                if key < 2216156334917 then
                  708
                else
                  1651
              else
                if key < 2221159329961 then
                  346
                else
                  1472
            else
              if key < 2233237847419 then
                if key < 2232086540440 then
                  91
                else
                  1211
              else
                if key < 2240533088184 then
                  164
                else
                  136
          else
            if key < 2254913693896 then
              if key < 2243919835365 then
                if key < 2242173736047 then
                  1512
                else
                  1615
              else
                if key < 2253958761176 then
                  224
                else
                  1870
            else
              if key < 2323994591757 then
                if key < 2323544344822 then
                  2594
                else
                  2372
              else
                if key < 2331951744048 then
                  503
                else
                  2055
        else
          if key < 2368536310765 then
            if key < 2351941969728 then
              if key < 2347554263572 then
                if key < 2345736688795 then
                  2182
                else
                  1680
              else
                if key < 2347793393611 then
                  1406
                else
                  615
            else
              if key < 2354658955351 then
                if key < 2353983815423 then
                  889
                else
                  1578
              else
                if key < 2358572023788 then
                  1103
                else
                  1949
          else
            if key < 2415028212642 then
              if key < 2412609112694 then
                if key < 2370332454335 then
                  2495
                else
                  2579
              else
                if key < 2412678063867 then
                  2671
                else
                  2588
            else
              if key < 2423367445892 then
                if key < 2418158920759 then
                  2240
                else
                  2472
              else
                if key < 2423474782402 then
                  2378
                else
                  2767
  else
    if key < 2687420960066 then
      if key < 2529690961394 then
        if key < 2451090875970 then
          if key < 2423474795514 then
            if key < 2423474793991 then
              if key < 2423474783271 then
                if key < 2423474783078 then
                  2765
                else
                  2764
              else
                if key < 2423474790804 then
                  2768
                else
                  2761
            else
              if key < 2423474794419 then
                if key < 2423474794332 then
                  2763
                else
                  2771
              else
                if key < 2423474794490 then
                  2769
                else
                  2766
          else
            if key < 2428726381597 then
              if key < 2425335024636 then
                if key < 2423474795522 then
                  2770
                else
                  2762
              else
                if key < 2427022817401 then
                  660
                else
                  420
            else
              if key < 2431756770509 then
                if key < 2430501084861 then
                  1088
                else
                  406
              else
                if key < 2432399536213 then
                  1455
                else
                  1352
        else
          if key < 2507719983261 then
            if key < 2460860304164 then
              if key < 2458566555570 then
                if key < 2452766857323 then
                  2674
                else
                  447
              else
                if key < 2458870922603 then
                  510
                else
                  1762
            else
              if key < 2467689880289 then
                if key < 2464773137858 then
                  1422
                else
                  1115
              else
                if key < 2505875908329 then
                  95
                else
                  785
          else
            if key < 2523362864665 then
              if key < 2514290395477 then
                if key < 2509661509008 then
                  1109
                else
                  875
              else
                if key < 2521280128323 then
                  2686
                else
                  2553
            else
              if key < 2528729384701 then
                if key < 2524341927941 then
                  2488
                else
                  1299
              else
                if key < 2529465904042 then
                  2363
                else
                  1001
      else
        if key < 2612774574733 then
          if key < 2568216331761 then
            if key < 2538375706578 then
              if key < 2535549126278 then
                if key < 2530246341913 then
                  496
                else
                  2658
              else
                if key < 2536399772914 then
                  437
                else
                  2205
            else
              if key < 2561432366326 then
                if key < 2545625598161 then
                  928
                else
                  1008
              else
                if key < 2568156554330 then
                  1515
                else
                  1918
          else
            if key < 2576388810817 then
              if key < 2573432260733 then
                if key < 2572295650429 then
                  1926
                else
                  1603
              else
                if key < 2576263115404 then
                  2536
                else
                  1135
            else
              if key < 2587212979523 then
                if key < 2581437373847 then
                  2314
                else
                  1622
              else
                if key < 2603568270110 then
                  2284
                else
                  519
        else
          if key < 2641078785664 then
            if key < 2618824854110 then
              if key < 2617753290211 then
                if key < 2614055900491 then
                  1373
                else
                  1076
              else
                if key < 2618697976107 then
                  135
                else
                  2038
            else
              if key < 2629671649651 then
                if key < 2622171544315 then
                  869
                else
                  1757
              else
                if key < 2630254576663 then
                  2237
                else
                  2416
          else
            if key < 2652533324433 then
              if key < 2649855767098 then
                if key < 2648520166548 then
                  1067
                else
                  2554
              else
                if key < 2652533324430 then
                  1379
                else
                  2710
            else
              if key < 2653277660830 then
                if key < 2652533324434 then
                  2710
                else
                  2710
              else
                if key < 2653278079608 then
                  2500
                else
                  1047
    else
      if key < 2920860982258 then
        if key < 2717959915071 then
          if key < 2717959849513 then
            if key < 2697247775352 then
              if key < 2687823076986 then
                if key < 2687729173703 then
                  1693
                else
                  1068
              else
                if key < 2689585822084 then
                  599
                else
                  1255
            else
              if key < 2712285757413 then
                if key < 2711382547980 then
                  954
                else
                  1181
              else
                if key < 2717390873701 then
                  2015
                else
                  978
          else
            if key < 2717959907458 then
              if key < 2717959852892 then
                if key < 2717959852764 then
                  2778
                else
                  2776
              else
                if key < 2717959853857 then
                  2775
                else
                  2779
            else
              if key < 2717959909596 then
                if key < 2717959909160 then
                  2774
                else
                  2782
              else
                if key < 2717959909951 then
                  2780
                else
                  2777
        else
          if key < 2735313619911 then
            if key < 2719598013529 then
              if key < 2718070454766 then
                if key < 2717959915114 then
                  2781
                else
                  2773
              else
                if key < 2718937238857 then
                  1246
                else
                  1238
            else
              if key < 2729093313601 then
                if key < 2728720004596 then
                  1487
                else
                  2002
              else
                if key < 2735053341934 then
                  1871
                else
                  2098
          else
            if key < 2911658910827 then
              if key < 2906205775270 then
                if key < 2736722219473 then
                  1529
                else
                  504
              else
                if key < 2909110697097 then
                  1434
                else
                  438
            else
              if key < 2913555532740 then
                if key < 2912543120114 then
                  547
                else
                  1215
              else
                if key < 2919454314885 then
                  1489
                else
                  404
      else
        if key < 2979660518961 then
          if key < 2956986057152 then
            if key < 2946832465805 then
              if key < 2926797482569 then
                if key < 2924994893977 then
                  1148
                else
                  1962
              else
                if key < 2933187224795 then
                  1878
                else
                  1584
            else
              if key < 2951574071508 then
                if key < 2949787232141 then
                  422
                else
                  699
              else
                if key < 2954459207632 then
                  568
                else
                  624
          else
            if key < 2969894273084 then
              if key < 2967059887635 then
                if key < 2962355788610 then
                  1601
                else
                  1970
              else
                if key < 2969893698351 then
                  560
                else
                  168
            else
              if key < 2971600068611 then
                if key < 2970425998672 then
                  2602
                else
                  1437
              else
                if key < 2971976216008 then
                  1787
                else
                  2028
        else
          if key < 3007646059946 then
            if key < 2992765998338 then
              if key < 2985182474470 then
                if key < 2981092230979 then
                  1741
                else
                  685
              else
                if key < 2986944966758 then
                  1797
                else
                  2265
            else
              if key < 3001881005051 then
                if key < 2997394892765 then
                  669
                else
                  1230
              else
                if key < 3003399829152 then
                  533
                else
                  1147
          else
            if key < 3094768832977 then
              if key < 3087979435336 then
                if key < 3008220912211 then
                  672
                else
                  1306
              else
                if key < 3087981580714 then
                  2071
                else
                  1322
            else
              if key < 3096492612322 then
                if key < 3095791458058 then
                  2693
                else
                  375
              else
                if key < 3099224158490 then
                  2610
                else
                  1955

private def bucket2 (key : Nat) : Nat :=
  if key < 3559224909733 then
    if key < 3302381033271 then
      if key < 3160476209104 then
        if key < 3148484169330 then
          if key < 3124467987234 then
            if key < 3107857329241 then
              if key < 3105609150269 then
                if key < 3103839185711 then
                  1013
                else
                  902
              else
                if key < 3107398623152 then
                  971
                else
                  1596
            else
              if key < 3119830709755 then
                if key < 3116714714151 then
                  2294
                else
                  2630
              else
                if key < 3123635849326 then
                  349
                else
                  2080
          else
            if key < 3139507572022 then
              if key < 3139177432728 then
                if key < 3124554868153 then
                  1679
                else
                  1610
              else
                if key < 3139421057322 then
                  1247
                else
                  2364
            else
              if key < 3146100693451 then
                if key < 3145035882261 then
                  421
                else
                  2033
              else
                if key < 3146571110673 then
                  1927
                else
                  2557
        else
          if key < 3160476206610 then
            if key < 3155246331680 then
              if key < 3148906867763 then
                if key < 3148771213485 then
                  2450
                else
                  638
              else
                if key < 3149868486792 then
                  1066
                else
                  425
            else
              if key < 3159254650902 then
                if key < 3157888918933 then
                  2262
                else
                  2478
              else
                if key < 3160476206480 then
                  1671
                else
                  2756
          else
            if key < 3160476208866 then
              if key < 3160476206654 then
                if key < 3160476206615 then
                  2754
                else
                  2753
              else
                if key < 3160476208798 then
                  2757
                else
                  2752
            else
              if key < 3160476208898 then
                if key < 3160476208883 then
                  2760
                else
                  2758
              else
                if key < 3160476209102 then
                  2755
                else
                  2759
      else
        if key < 3267276315410 then
          if key < 3228121512853 then
            if key < 3217703930511 then
              if key < 3170944233258 then
                if key < 3160541733041 then
                  2751
                else
                  1465
              else
                if key < 3215200990134 then
                  1719
                else
                  193
            else
              if key < 3221524458927 then
                if key < 3218563715116 then
                  2698
                else
                  132
              else
                if key < 3224956813611 then
                  2442
                else
                  2281
          else
            if key < 3267276259142 then
              if key < 3267276255763 then
                if key < 3233514034605 then
                  1995
                else
                  2494
              else
                if key < 3267276259014 then
                  2778
                else
                  2776
            else
              if key < 3267276297771 then
                if key < 3267276260107 then
                  2775
                else
                  2779
              else
                if key < 3267276313708 then
                  2772
                else
                  2774
        else
          if key < 3284561466166 then
            if key < 3268967037922 then
              if key < 3267276321321 then
                if key < 3267276315846 then
                  2782
                else
                  2780
              else
                if key < 3267276321364 then
                  2781
                else
                  2773
            else
              if key < 3271880543345 then
                if key < 3270150606944 then
                  1468
                else
                  641
              else
                if key < 3284379055230 then
                  1403
                else
                  1053
          else
            if key < 3299110632279 then
              if key < 3285616104476 then
                if key < 3285453786133 then
                  1183
                else
                  128
              else
                if key < 3286392454785 then
                  737
                else
                  1017
            else
              if key < 3302381033052 then
                if key < 3302381032402 then
                  1153
                else
                  2767
              else
                if key < 3302381033078 then
                  2765
                else
                  2764
    else
      if key < 3371047180682 then
        if key < 3347354151834 then
          if key < 3304652759729 then
            if key < 3302381044419 then
              if key < 3302381043991 then
                if key < 3302381040804 then
                  2768
                else
                  2761
              else
                if key < 3302381044332 then
                  2763
                else
                  2771
            else
              if key < 3302381045522 then
                if key < 3302381044490 then
                  2769
                else
                  2766
              else
                if key < 3302455382296 then
                  2762
                else
                  1327
          else
            if key < 3320855831457 then
              if key < 3310467211761 then
                if key < 3309068099441 then
                  1337
                else
                  1251
              else
                if key < 3311942240097 then
                  2701
                else
                  1805
            else
              if key < 3340801713960 then
                if key < 3330299252132 then
                  318
                else
                  376
              else
                if key < 3340853831834 then
                  2042
                else
                  1961
        else
          if key < 3366410865417 then
            if key < 3366410591948 then
              if key < 3363727162933 then
                if key < 3350186161776 then
                  372
                else
                  1908
              else
                if key < 3366410575691 then
                  2400
                else
                  2789
            else
              if key < 3366410597413 then
                if key < 3366410592585 then
                  2787
                else
                  2786
              else
                if key < 3366410785730 then
                  2790
                else
                  2783
          else
            if key < 3366410903484 then
              if key < 3366410876107 then
                if key < 3366410873927 then
                  2785
                else
                  2793
              else
                if key < 3366410877880 then
                  2791
                else
                  2788
            else
              if key < 3368869286173 then
                if key < 3366410903698 then
                  2792
                else
                  2784
              else
                if key < 3370501512733 then
                  2085
                else
                  684
      else
        if key < 3490493901491 then
          if key < 3455003270735 then
            if key < 3404763306920 then
              if key < 3382196705101 then
                if key < 3381792782735 then
                  1687
                else
                  1563
              else
                if key < 3385451377019 then
                  2445
                else
                  972
            else
              if key < 3412916631528 then
                if key < 3409152683805 then
                  764
                else
                  208
              else
                if key < 3453445086778 then
                  682
                else
                  1911
          else
            if key < 3473301488979 then
              if key < 3457803972472 then
                if key < 3455111450673 then
                  2280
                else
                  442
              else
                if key < 3459986651632 then
                  2373
                else
                  1561
            else
              if key < 3489060289455 then
                if key < 3484236147221 then
                  830
                else
                  597
              else
                if key < 3489334793461 then
                  1597
                else
                  930
        else
          if key < 3526412779492 then
            if key < 3498013489326 then
              if key < 3497700555567 then
                if key < 3490652717279 then
                  1822
                else
                  826
              else
                if key < 3497814112170 then
                  1110
                else
                  539
            else
              if key < 3516317915901 then
                if key < 3502889227930 then
                  122
                else
                  1380
              else
                if key < 3522175461351 then
                  115
                else
                  1790
          else
            if key < 3542068137153 then
              if key < 3530423680972 then
                if key < 3527116166526 then
                  220
                else
                  667
              else
                if key < 3541834404901 then
                  1340
                else
                  2090
            else
              if key < 3542287973889 then
                if key < 3542103857728 then
                  428
                else
                  1851
              else
                if key < 3552960729861 then
                  2604
                else
                  109
  else
    if key < 4065645137790 then
      if key < 3645674912836 then
        if key < 3597487926910 then
          if key < 3573460278369 then
            if key < 3565109011946 then
              if key < 3564722908642 then
                if key < 3561874425585 then
                  1474
                else
                  297
              else
                if key < 3565027944488 then
                  1005
                else
                  2115
            else
              if key < 3568305416779 then
                if key < 3566368805697 then
                  872
                else
                  1366
              else
                if key < 3573348798154 then
                  1721
                else
                  451
          else
            if key < 3590316584948 then
              if key < 3589286196205 then
                if key < 3577793629484 then
                  1477
                else
                  1796
              else
                if key < 3589529420954 then
                  2460
                else
                  1374
            else
              if key < 3597487925360 then
                if key < 3597487925230 then
                  385
                else
                  2756
              else
                if key < 3597487925404 then
                  2754
                else
                  2757
        else
          if key < 3633889904161 then
            if key < 3597487927648 then
              if key < 3597487927616 then
                if key < 3597487927548 then
                  2750
                else
                  2752
              else
                if key < 3597487927633 then
                  2760
                else
                  2758
            else
              if key < 3597487927854 then
                if key < 3597487927852 then
                  2755
                else
                  2759
              else
                if key < 3599107330190 then
                  2751
                else
                  2410
          else
            if key < 3641998482209 then
              if key < 3641465486192 then
                if key < 3637002665327 then
                  578
                else
                  1519
              else
                if key < 3641935130713 then
                  203
                else
                  434
            else
              if key < 3643532940076 then
                if key < 3642371833796 then
                  1674
                else
                  1524
              else
                if key < 3644271843070 then
                  1890
                else
                  1270
      else
        if key < 4051629270073 then
          if key < 4046983028838 then
            if key < 3649612864153 then
              if key < 3646041435036 then
                if key < 3645886959588 then
                  758
                else
                  779
              else
                if key < 3647744776633 then
                  2527
                else
                  936
            else
              if key < 4039115065827 then
                if key < 4034825344720 then
                  2349
                else
                  2681
              else
                if key < 4039565751054 then
                  2123
                else
                  189
          else
            if key < 4051622236519 then
              if key < 4051621814160 then
                if key < 4048600458829 then
                  789
                else
                  255
              else
                if key < 4051622220585 then
                  2811
                else
                  2809
            else
              if key < 4051627065136 then
                if key < 4051622357207 then
                  2808
                else
                  2812
              else
                if key < 4051629057316 then
                  2805
                else
                  2807
        else
          if key < 4056812914886 then
            if key < 4051630014327 then
              if key < 4051629368889 then
                if key < 4051629324559 then
                  2815
                else
                  2813
              else
                if key < 4051630008992 then
                  2810
                else
                  2814
            else
              if key < 4053570872888 then
                if key < 4051792337271 then
                  2806
                else
                  877
              else
                if key < 4054475483042 then
                  1021
                else
                  798
          else
            if key < 4062302481734 then
              if key < 4057474461333 then
                if key < 4056910715054 then
                  2696
                else
                  1083
              else
                if key < 4061732848896 then
                  843
                else
                  2266
            else
              if key < 4065645137777 then
                if key < 4065645137776 then
                  1447
                else
                  2725
              else
                if key < 4065645137778 then
                  2725
                else
                  2725
    else
      if key < 4131697817352 then
        if key < 4096107751111 then
          if key < 4085049555866 then
            if key < 4065651284233 then
              if key < 4065645137796 then
                if key < 4065645137795 then
                  2725
                else
                  2725
              else
                if key < 4065645137797 then
                  2725
                else
                  2725
            else
              if key < 4072796669179 then
                if key < 4068331597259 then
                  291
                else
                  461
              else
                if key < 4073089131767 then
                  1884
                else
                  2324
          else
            if key < 4090738072096 then
              if key < 4086079440865 then
                if key < 4086069954110 then
                  107
                else
                  2413
              else
                if key < 4087273809610 then
                  215
                else
                  468
            else
              if key < 4092803370146 then
                if key < 4091154026382 then
                  430
                else
                  918
              else
                if key < 4095811189301 then
                  2105
                else
                  2637
        else
          if key < 4098971021369 then
            if key < 4096234496308 then
              if key < 4096180251178 then
                if key < 4096161380070 then
                  83
                else
                  2084
              else
                if key < 4096234496305 then
                  1815
                else
                  2716
            else
              if key < 4098090497888 then
                if key < 4096234496309 then
                  2716
                else
                  2716
              else
                if key < 4098712448705 then
                  1371
                else
                  469
          else
            if key < 4108170340411 then
              if key < 4106339021516 then
                if key < 4102435690401 then
                  2184
                else
                  1947
              else
                if key < 4106705263402 then
                  609
                else
                  2200
            else
              if key < 4126654066208 then
                if key < 4112899253483 then
                  358
                else
                  596
              else
                if key < 4130987588085 then
                  1320
                else
                  1323
      else
        if key < 4148652950296 then
          if key < 4145156856547 then
            if key < 4145156856527 then
              if key < 4145064301817 then
                if key < 4140701593035 then
                  2689
                else
                  486
              else
                if key < 4145156856526 then
                  1033
                else
                  2717
            else
              if key < 4145156856545 then
                if key < 4145156856528 then
                  2717
                else
                  2717
              else
                if key < 4145156856546 then
                  2717
                else
                  2717
          else
            if key < 4148652950277 then
              if key < 4146824001164 then
                if key < 4146368584795 then
                  2717
                else
                  1772
              else
                if key < 4148652950276 then
                  2052
                else
                  2720
            else
              if key < 4148652950290 then
                if key < 4148652950278 then
                  2720
                else
                  2720
              else
                if key < 4148652950295 then
                  2720
                else
                  2720
        else
          if key < 4179556496445 then
            if key < 4170147565417 then
              if key < 4149038446177 then
                if key < 4148652950297 then
                  2720
                else
                  2720
              else
                if key < 4170128052565 then
                  725
                else
                  2376
            else
              if key < 4170625729885 then
                if key < 4170147822115 then
                  154
                else
                  1274
              else
                if key < 4171524091320 then
                  1777
                else
                  205
          else
            if key < 4223365459235 then
              if key < 4215369418270 then
                if key < 4214132584236 then
                  290
                else
                  1986
              else
                if key < 4220176475988 then
                  1071
                else
                  127
            else
              if key < 4239303445895 then
                if key < 4238137083214 then
                  1847
                else
                  1364
              else
                if key < 4243365654083 then
                  795
                else
                  359

private def bucket3 (key : Nat) : Nat :=
  if key < 5387962721615 then
    if key < 4416226477614 then
      if key < 4299392222240 then
        if key < 4254529483014 then
          if key < 4254529469902 then
            if key < 4251314080702 then
              if key < 4245980739958 then
                if key < 4244166160684 then
                  532
                else
                  2464
              else
                if key < 4247769704152 then
                  2444
                else
                  159
            else
              if key < 4252774166616 then
                if key < 4252162865071 then
                  1784
                else
                  1617
              else
                if key < 4253694575292 then
                  739
                else
                  2128
          else
            if key < 4254529478304 then
              if key < 4254529470578 then
                if key < 4254529470552 then
                  2767
                else
                  2765
              else
                if key < 4254529470771 then
                  2764
                else
                  2768
            else
              if key < 4254529481832 then
                if key < 4254529481491 then
                  2761
                else
                  2763
              else
                if key < 4254529481990 then
                  2771
                else
                  2766
        else
          if key < 4283844603384 then
            if key < 4261091587302 then
              if key < 4254867361213 then
                if key < 4254529483022 then
                  2770
                else
                  2762
              else
                if key < 4258371005295 then
                  81
                else
                  335
            else
              if key < 4265489017860 then
                if key < 4263481232698 then
                  80
                else
                  213
              else
                if key < 4279406134589 then
                  1859
                else
                  2361
          else
            if key < 4297219088163 then
              if key < 4285494028709 then
                if key < 4284255944347 then
                  1669
                else
                  604
              else
                if key < 4288404527778 then
                  1567
                else
                  2484
            else
              if key < 4299392222105 then
                if key < 4299370754803 then
                  2660
                else
                  2367
              else
                if key < 4299392222235 then
                  2756
                else
                  2754
      else
        if key < 4326983738890 then
          if key < 4299392224729 then
            if key < 4299392224491 then
              if key < 4299392223785 then
                if key < 4299392222279 then
                  2753
                else
                  2757
              else
                if key < 4299392224423 then
                  2750
                else
                  2752
            else
              if key < 4299392224523 then
                if key < 4299392224508 then
                  2760
                else
                  2758
              else
                if key < 4299392224727 then
                  2755
                else
                  2759
          else
            if key < 4306410576739 then
              if key < 4301048619726 then
                if key < 4300797482597 then
                  2751
                else
                  395
              else
                if key < 4301177172867 then
                  1444
                else
                  1341
            else
              if key < 4320635457903 then
                if key < 4308235241682 then
                  499
                else
                  84
              else
                if key < 4320746534007 then
                  485
                else
                  2647
        else
          if key < 4397029047790 then
            if key < 4340748180957 then
              if key < 4329975027788 then
                if key < 4329383717771 then
                  1504
                else
                  2525
              else
                if key < 4338462236447 then
                  2303
                else
                  858
            else
              if key < 4354146820695 then
                if key < 4344668419044 then
                  2405
                else
                  1368
              else
                if key < 4361707934011 then
                  943
                else
                  2087
          else
            if key < 4405589107151 then
              if key < 4398588128602 then
                if key < 4397408372173 then
                  536
                else
                  1478
              else
                if key < 4398869462076 then
                  393
                else
                  1137
            else
              if key < 4411733760519 then
                if key < 4409092508826 then
                  613
                else
                  2017
              else
                if key < 4413250465292 then
                  1786
                else
                  658
    else
      if key < 4517960848805 then
        if key < 4475173472235 then
          if key < 4444670962983 then
            if key < 4439424435490 then
              if key < 4434986467792 then
                if key < 4432293581767 then
                  661
                else
                  1311
              else
                if key < 4438663407576 then
                  1002
                else
                  338
            else
              if key < 4443917404315 then
                if key < 4442532752170 then
                  2069
                else
                  1236
              else
                if key < 4444451508322 then
                  1916
                else
                  627
          else
            if key < 4459002157410 then
              if key < 4448886112276 then
                if key < 4446805612233 then
                  414
                else
                  1454
              else
                if key < 4458238051727 then
                  1708
                else
                  2687
            else
              if key < 4471788022851 then
                if key < 4459688628347 then
                  2431
                else
                  2270
              else
                if key < 4475173472105 then
                  117
                else
                  2756
        else
          if key < 4475173474729 then
            if key < 4475173474423 then
              if key < 4475173472279 then
                if key < 4475173472240 then
                  2754
                else
                  2753
              else
                if key < 4475173473785 then
                  2757
                else
                  2750
            else
              if key < 4475173474508 then
                if key < 4475173474491 then
                  2752
                else
                  2760
              else
                if key < 4475173474523 then
                  2758
                else
                  2755
          else
            if key < 4505697919772 then
              if key < 4478868431916 then
                if key < 4476510885513 then
                  2751
                else
                  1240
              else
                if key < 4484734497980 then
                  307
                else
                  1897
            else
              if key < 4512564224317 then
                if key < 4511544495069 then
                  2269
                else
                  586
              else
                if key < 4512796045923 then
                  919
                else
                  1811
      else
        if key < 5376377559652 then
          if key < 4529367025255 then
            if key < 4523118037170 then
              if key < 4520120498930 then
                if key < 4519979821523 then
                  104
                else
                  209
              else
                if key < 4520782001819 then
                  656
                else
                  1329
            else
              if key < 4527702854522 then
                if key < 4526542247571 then
                  1840
                else
                  1463
              else
                if key < 4527971026764 then
                  2104
                else
                  1355
          else
            if key < 4543874657542 then
              if key < 4534518731663 then
                if key < 4532554504866 then
                  440
                else
                  2449
              else
                if key < 4543096962066 then
                  2399
                else
                  1663
            else
              if key < 5376085479135 then
                if key < 4543905552632 then
                  768
                else
                  2516
              else
                if key < 5376377559651 then
                  305
                else
                  2726
        else
          if key < 5387961162867 then
            if key < 5376377559671 then
              if key < 5376377559665 then
                if key < 5376377559653 then
                  2726
                else
                  2726
              else
                if key < 5376377559670 then
                  2726
                else
                  2726
            else
              if key < 5385574051771 then
                if key < 5376377559672 then
                  2726
                else
                  2726
              else
                if key < 5387961081582 then
                  1151
                else
                  2800
          else
            if key < 5387962530213 then
              if key < 5387961190191 then
                if key < 5387961166053 then
                  2798
                else
                  2797
              else
                if key < 5387962131777 then
                  2801
                else
                  2794
            else
              if key < 5387962583661 then
                if key < 5387962572764 then
                  2796
                else
                  2804
              else
                if key < 5387962720548 then
                  2802
                else
                  2803
  else
    if key < 5841424436164 then
      if key < 5507401201070 then
        if key < 5471451393608 then
          if key < 5430230635573 then
            if key < 5420926517423 then
              if key < 5391673084171 then
                if key < 5388297297569 then
                  2795
                else
                  1210
              else
                if key < 5413172299464 then
                  2088
                else
                  2607
            else
              if key < 5426981213014 then
                if key < 5426438723860 then
                  366
                else
                  807
              else
                if key < 5429905685771 then
                  2210
                else
                  142
          else
            if key < 5459393211821 then
              if key < 5449067602171 then
                if key < 5440962632235 then
                  1490
                else
                  853
              else
                if key < 5457077896679 then
                  1993
                else
                  1193
            else
              if key < 5469184211480 then
                if key < 5459819861114 then
                  1415
                else
                  663
              else
                if key < 5469318720479 then
                  171
                else
                  110
        else
          if key < 5502719006790 then
            if key < 5480488736361 then
              if key < 5474210325148 then
                if key < 5472540597166 then
                  1381
                else
                  1131
              else
                if key < 5475396232384 then
                  1939
                else
                  662
            else
              if key < 5502455493028 then
                if key < 5486253577103 then
                  517
                else
                  412
              else
                if key < 5502647865365 then
                  767
                else
                  855
          else
            if key < 5504205694758 then
              if key < 5503068271144 then
                if key < 5502875150328 then
                  999
                else
                  821
              else
                if key < 5503201977386 then
                  1425
                else
                  2703
            else
              if key < 5504829732735 then
                if key < 5504673599491 then
                  408
                else
                  1925
              else
                if key < 5507381293977 then
                  587
                else
                  2354
      else
        if key < 5621048598846 then
          if key < 5588205197055 then
            if key < 5512551002067 then
              if key < 5509510790244 then
                if key < 5507437135527 then
                  1755
                else
                  183
              else
                if key < 5511929956010 then
                  1825
                else
                  1647
            else
              if key < 5587630590415 then
                if key < 5521078740847 then
                  2345
                else
                  897
              else
                if key < 5587965012888 then
                  2165
                else
                  2425
          else
            if key < 5598648083260 then
              if key < 5591203957647 then
                if key < 5590546449579 then
                  690
                else
                  1846
              else
                if key < 5591849977757 then
                  754
                else
                  2643
            else
              if key < 5617508566904 then
                if key < 5610445005059 then
                  1155
                else
                  2145
              else
                if key < 5620492602927 then
                  162
                else
                  973
        else
          if key < 5811544223708 then
            if key < 5636800902555 then
              if key < 5624734987080 then
                if key < 5621712135734 then
                  534
                else
                  211
              else
                if key < 5635769950698 then
                  1184
                else
                  1705
            else
              if key < 5636800902559 then
                if key < 5636800902558 then
                  2708
                else
                  2708
              else
                if key < 5807144080334 then
                  2708
                else
                  811
          else
            if key < 5820091341660 then
              if key < 5815531068271 then
                if key < 5811553777755 then
                  2575
                else
                  2502
              else
                if key < 5816379153301 then
                  1075
                else
                  2561
            else
              if key < 5832974913492 then
                if key < 5823527717104 then
                  1205
                else
                  2417
              else
                if key < 5833669655570 then
                  2492
                else
                  628
    else
      if key < 5931302272922 then
        if key < 5870736459116 then
          if key < 5856515834238 then
            if key < 5847579830113 then
              if key < 5842399340834 then
                if key < 5842399053358 then
                  1118
                else
                  1722
              else
                if key < 5846457299417 then
                  150
                else
                  759
            else
              if key < 5848239122078 then
                if key < 5848112472452 then
                  277
                else
                  513
              else
                if key < 5855987348514 then
                  317
                else
                  2418
          else
            if key < 5863484050486 then
              if key < 5861421747778 then
                if key < 5856700829553 then
                  1748
                else
                  1828
              else
                if key < 5862764723839 then
                  2191
                else
                  813
            else
              if key < 5865866057144 then
                if key < 5863612632266 then
                  1874
                else
                  2510
              else
                if key < 5866584116671 then
                  1039
                else
                  2225
        else
          if key < 5923244987791 then
            if key < 5923113713396 then
              if key < 5885580629886 then
                if key < 5884292739613 then
                  2125
                else
                  2479
              else
                if key < 5888089214170 then
                  1100
                else
                  1321
            else
              if key < 5923124272361 then
                if key < 5923123874011 then
                  17
                else
                  15
              else
                if key < 5923127289555 then
                  14
                else
                  18
          else
            if key < 5923302581604 then
              if key < 5923300111204 then
                if key < 5923294792276 then
                  11
                else
                  13
              else
                if key < 5923301473351 then
                  21
                else
                  19
            else
              if key < 5923318717571 then
                if key < 5923318584184 then
                  16
                else
                  20
              else
                if key < 5927376791163 then
                  12
                else
                  899
      else
        if key < 5983830928402 then
          if key < 5957817991297 then
            if key < 5937882550232 then
              if key < 5933293248819 then
                if key < 5933196633863 then
                  2179
                else
                  2208
              else
                if key < 5933566646664 then
                  1988
                else
                  505
            else
              if key < 5940706195861 then
                if key < 5940103342015 then
                  1228
                else
                  2592
              else
                if key < 5957566195888 then
                  2286
                else
                  681
          else
            if key < 5965140711797 then
              if key < 5961143675516 then
                if key < 5957986508391 then
                  455
                else
                  1742
              else
                if key < 5962869596190 then
                  271
                else
                  1598
            else
              if key < 5977347377433 then
                if key < 5971840181578 then
                  1243
                else
                  1043
              else
                if key < 5978714146286 then
                  1294
                else
                  797
        else
          if key < 6010104154308 then
            if key < 6001627295894 then
              if key < 5994455435432 then
                if key < 5986502179272 then
                  563
                else
                  1421
              else
                if key < 5997775633163 then
                  820
                else
                  2385
            else
              if key < 6009720387244 then
                if key < 6004900826203 then
                  262
                else
                  2018
              else
                if key < 6009865553845 then
                  2228
                else
                  239
          else
            if key < 6014681958458 then
              if key < 6014137634021 then
                if key < 6014009345922 then
                  1910
                else
                  2567
              else
                if key < 6014243781940 then
                  1007
                else
                  1832
            else
              if key < 6021815050492 then
                if key < 6016188616682 then
                  792
                else
                  1023
              else
                if key < 6031264090766 then
                  518
                else
                  320

private def bucket4 (key : Nat) : Nat :=
  if key < 6451797784630 then
    if key < 6265580795802 then
      if key < 6183820494490 then
        if key < 6055336235744 then
          if key < 6052329819184 then
            if key < 6044410473259 then
              if key < 6032850657640 then
                if key < 6032523287705 then
                  210
                else
                  281
              else
                if key < 6035699563470 then
                  1176
                else
                  2680
            else
              if key < 6047195400695 then
                if key < 6044568778829 then
                  265
                else
                  2606
              else
                if key < 6051421212770 then
                  378
                else
                  2381
          else
            if key < 6052891231540 then
              if key < 6052891231527 then
                if key < 6052891231526 then
                  893
                else
                  2718
              else
                if key < 6052891231528 then
                  2718
                else
                  2718
            else
              if key < 6052891231546 then
                if key < 6052891231545 then
                  2718
                else
                  2718
              else
                if key < 6052891231547 then
                  2718
                else
                  2718
        else
          if key < 6155844021695 then
            if key < 6069429892710 then
              if key < 6055746849507 then
                if key < 6055387641513 then
                  1105
                else
                  212
              else
                if key < 6058571048520 then
                  2646
                else
                  1495
            else
              if key < 6147270174763 then
                if key < 6070357180354 then
                  865
                else
                  749
              else
                if key < 6154998295402 then
                  77
                else
                  310
          else
            if key < 6168269172596 then
              if key < 6157599917357 then
                if key < 6157504621278 then
                  937
                else
                  1302
              else
                if key < 6166903247444 then
                  562
                else
                  676
            else
              if key < 6175889581777 then
                if key < 6171055823304 then
                  459
                else
                  247
              else
                if key < 6176360463516 then
                  2288
                else
                  2187
      else
        if key < 6212984513778 then
          if key < 6204694261161 then
            if key < 6190130402736 then
              if key < 6188446459886 then
                if key < 6184721025333 then
                  1175
                else
                  2447
              else
                if key < 6189535338491 then
                  1525
                else
                  2227
            else
              if key < 6204087240819 then
                if key < 6190725629507 then
                  1469
                else
                  712
              else
                if key < 6204664800388 then
                  2664
                else
                  2341
          else
            if key < 6208702490986 then
              if key < 6206407451017 then
                if key < 6205050653263 then
                  979
                else
                  906
              else
                if key < 6208402486772 then
                  1581
                else
                  1735
            else
              if key < 6212211259948 then
                if key < 6211024791948 then
                  2215
                else
                  1046
              else
                if key < 6212928169796 then
                  956
                else
                  1507
        else
          if key < 6238933680080 then
            if key < 6229317060290 then
              if key < 6221578587860 then
                if key < 6221507114285 then
                  482
                else
                  677
              else
                if key < 6222311395923 then
                  546
                else
                  2580
            else
              if key < 6237409791073 then
                if key < 6237147693558 then
                  2011
                else
                  2020
              else
                if key < 6238803493204 then
                  350
                else
                  2423
          else
            if key < 6265580514460 then
              if key < 6265580497566 then
                if key < 6249256942603 then
                  950
                else
                  1868
              else
                if key < 6265580513823 then
                  2789
                else
                  2787
            else
              if key < 6265580707605 then
                if key < 6265580519288 then
                  2786
                else
                  2790
              else
                if key < 6265580787292 then
                  2783
                else
                  2785
    else
      if key < 6345572473510 then
        if key < 6273696804273 then
          if key < 6268581787648 then
            if key < 6265694644321 then
              if key < 6265580799755 then
                if key < 6265580797982 then
                  2793
                else
                  2791
              else
                if key < 6265580825573 then
                  2788
                else
                  2784
            else
              if key < 6267161786055 then
                if key < 6267006577384 then
                  776
                else
                  446
              else
                if key < 6267439244915 then
                  896
                else
                  1349
          else
            if key < 6273696803823 then
              if key < 6273696803796 then
                if key < 6268755128523 then
                  1298
                else
                  1301
              else
                if key < 6273696803822 then
                  2747
                else
                  2747
            else
              if key < 6273696804132 then
                if key < 6273696803830 then
                  2747
                else
                  2747
              else
                if key < 6273696804259 then
                  2747
                else
                  2747
        else
          if key < 6285239503482 then
            if key < 6281845147069 then
              if key < 6273696804320 then
                if key < 6273696804279 then
                  2747
                else
                  2747
              else
                if key < 6273850465211 then
                  2747
                else
                  313
            else
              if key < 6284314817860 then
                if key < 6281875711296 then
                  2665
                else
                  2409
              else
                if key < 6284346905072 then
                  187
                else
                  1307
          else
            if key < 6337445189883 then
              if key < 6327137482983 then
                if key < 6322373680744 then
                  1641
                else
                  1359
              else
                if key < 6327163783305 then
                  1824
                else
                  732
            else
              if key < 6342030408847 then
                if key < 6340858290866 then
                  295
                else
                  483
              else
                if key < 6344085376277 then
                  1576
                else
                  1810
      else
        if key < 6418168404448 then
          if key < 6388075342460 then
            if key < 6385349403321 then
              if key < 6381440798973 then
                if key < 6345608817767 then
                  2359
                else
                  871
              else
                if key < 6384963213171 then
                  1372
                else
                  315
            else
              if key < 6387114037069 then
                if key < 6385444027577 then
                  1853
                else
                  724
              else
                if key < 6387191060046 then
                  2121
                else
                  1661
          else
            if key < 6395484971329 then
              if key < 6394333177948 then
                if key < 6388155913714 then
                  1481
                else
                  2379
              else
                if key < 6395172806110 then
                  2333
                else
                  2622
            else
              if key < 6399747955895 then
                if key < 6396086806801 then
                  2307
                else
                  2246
              else
                if key < 6418168388191 then
                  1420
                else
                  2789
        else
          if key < 6418168716198 then
            if key < 6418168686427 then
              if key < 6418168409913 then
                if key < 6418168405085 then
                  2787
                else
                  2786
              else
                if key < 6418168598230 then
                  2790
                else
                  2783
            else
              if key < 6418168690380 then
                if key < 6418168688607 then
                  2793
                else
                  2791
              else
                if key < 6418168715984 then
                  2788
                else
                  2792
          else
            if key < 6428011631951 then
              if key < 6422929020691 then
                if key < 6420180969671 then
                  2784
                else
                  1030
              else
                if key < 6426548098573 then
                  2304
                else
                  1178
            else
              if key < 6432757173547 then
                if key < 6429917630886 then
                  2207
                else
                  1014
              else
                if key < 6435333800267 then
                  1273
                else
                  343
  else
    if key < 6796073114142 then
      if key < 6526419073207 then
        if key < 6504178334101 then
          if key < 6464583648796 then
            if key < 6458324104176 then
              if key < 6456380555654 then
                if key < 6452485088851 then
                  1177
                else
                  1906
              else
                if key < 6456804507322 then
                  238
                else
                  974
            else
              if key < 6459796653559 then
                if key < 6458331811476 then
                  2631
                else
                  873
              else
                if key < 6463969986172 then
                  2346
                else
                  300
          else
            if key < 6467734981540 then
              if key < 6467734981527 then
                if key < 6467637340259 then
                  478
                else
                  755
              else
                if key < 6467734981528 then
                  2723
                else
                  2723
            else
              if key < 6467734981546 then
                if key < 6467734981545 then
                  2723
                else
                  2723
              else
                if key < 6467734981547 then
                  2723
                else
                  2723
        else
          if key < 6506726747116 then
            if key < 6506726736177 then
              if key < 6506707445826 then
                if key < 6504610689926 then
                  1718
                else
                  1827
              else
                if key < 6506726735527 then
                  145
                else
                  2767
            else
              if key < 6506726736396 then
                if key < 6506726736203 then
                  2765
                else
                  2764
              else
                if key < 6506726743929 then
                  2768
                else
                  2761
          else
            if key < 6506726748639 then
              if key < 6506726747544 then
                if key < 6506726747457 then
                  2763
                else
                  2771
              else
                if key < 6506726747615 then
                  2769
                else
                  2766
            else
              if key < 6525410824555 then
                if key < 6510171651442 then
                  2770
                else
                  935
              else
                if key < 6525968998163 then
                  834
                else
                  2661
      else
        if key < 6731417221210 then
          if key < 6544117651307 then
            if key < 6542537202107 then
              if key < 6533257065897 then
                if key < 6527386256954 then
                  944
                else
                  241
              else
                if key < 6541049586959 then
                  1909
                else
                  970
            else
              if key < 6543686245595 then
                if key < 6543423677221 then
                  1234
                else
                  2518
              else
                if key < 6544019809669 then
                  1560
                else
                  1128
          else
            if key < 6720970266596 then
              if key < 6547049638490 then
                if key < 6547011025988 then
                  330
                else
                  2526
              else
                if key < 6550518704184 then
                  2452
                else
                  601
            else
              if key < 6728120405366 then
                if key < 6727450473944 then
                  2025
                else
                  340
              else
                if key < 6730451997364 then
                  2278
                else
                  2111
        else
          if key < 6760536544744 then
            if key < 6746720829607 then
              if key < 6740304409577 then
                if key < 6737523075957 then
                  1004
                else
                  1568
              else
                if key < 6746636478540 then
                  1304
                else
                  2051
            else
              if key < 6748624534852 then
                if key < 6747028442352 then
                  2167
                else
                  2684
              else
                if key < 6758807256035 then
                  1335
                else
                  129
          else
            if key < 6776314583898 then
              if key < 6769254526008 then
                if key < 6760799860433 then
                  595
                else
                  2192
              else
                if key < 6776224487051 then
                  783
                else
                  2634
            else
              if key < 6784317212133 then
                if key < 6776800360477 then
                  603
                else
                  2124
              else
                if key < 6784554381010 then
                  2435
                else
                  237
    else
      if key < 6982703309135 then
        if key < 6918831475232 then
          if key < 6819683448516 then
            if key < 6814413599633 then
              if key < 6808061299636 then
                if key < 6807572920404 then
                  1062
                else
                  2223
              else
                if key < 6808334642603 then
                  1544
                else
                  2097
            else
              if key < 6815350173796 then
                if key < 6814752681736 then
                  490
                else
                  2448
              else
                if key < 6815753240441 then
                  1537
                else
                  2587
          else
            if key < 6909822490264 then
              if key < 6900178033471 then
                if key < 6823442726036 then
                  1123
                else
                  1670
              else
                if key < 6901020161788 then
                  1038
                else
                  452
            else
              if key < 6911419018948 then
                if key < 6911160719701 then
                  333
                else
                  657
              else
                if key < 6914494284734 then
                  940
                else
                  1985
        else
          if key < 6948129349333 then
            if key < 6925465257401 then
              if key < 6923309875727 then
                if key < 6923256286447 then
                  2419
                else
                  1667
              else
                if key < 6923417313571 then
                  184
                else
                  816
            else
              if key < 6946254092096 then
                if key < 6938307514151 then
                  79
                else
                  2148
              else
                if key < 6946588256547 then
                  2519
                else
                  1367
          else
            if key < 6955101331521 then
              if key < 6952652613028 then
                if key < 6948440946485 then
                  1394
                else
                  905
              else
                if key < 6953215074555 then
                  2127
                else
                  1760
            else
              if key < 6971202997169 then
                if key < 6963535990821 then
                  1629
                else
                  398
              else
                if key < 6973968001204 then
                  2016
                else
                  577
      else
        if key < 7028519966948 then
          if key < 7008128454321 then
            if key < 6986530318327 then
              if key < 6983526977427 then
                if key < 6983454873884 then
                  1412
                else
                  1940
              else
                if key < 6984949309669 then
                  1856
                else
                  1948
            else
              if key < 6997910776316 then
                if key < 6997879722304 then
                  511
                else
                  715
              else
                if key < 7006017489703 then
                  995
                else
                  1575
          else
            if key < 7011935184738 then
              if key < 7008573507319 then
                if key < 7008146597080 then
                  2068
                else
                  2582
              else
                if key < 7011810674291 then
                  87
                else
                  556
            else
              if key < 7027848091913 then
                if key < 7012439592691 then
                  1497
                else
                  2327
              else
                if key < 7028399096478 then
                  2659
                else
                  233
        else
          if key < 7028520278484 then
            if key < 7028520240417 then
              if key < 7028519972413 then
                if key < 7028519967585 then
                  2787
                else
                  2786
              else
                if key < 7028520160730 then
                  2790
                else
                  2783
            else
              if key < 7028520251107 then
                if key < 7028520248927 then
                  2785
                else
                  2793
              else
                if key < 7028520252880 then
                  2791
                else
                  2788
          else
            if key < 7035262137164 then
              if key < 7029857060359 then
                if key < 7028520278698 then
                  2792
                else
                  2784
              else
                if key < 7030781891741 then
                  85
                else
                  336
            else
              if key < 7036602861136 then
                if key < 7036189704288 then
                  105
                else
                  337
              else
                if key < 7037074638839 then
                  2106
                else
                  1837

private def bucket5 (key : Nat) : Nat :=
  if key < 7405618267009 then
    if key < 7291429527757 then
      if key < 7120279430835 then
        if key < 7089960301741 then
          if key < 7045844458044 then
            if key < 7038430767101 then
              if key < 7038430767016 then
                if key < 7038430767014 then
                  2738
                else
                  2738
              else
                if key < 7038430767076 then
                  2738
                else
                  2738
            else
              if key < 7038430767114 then
                if key < 7038430767105 then
                  2738
                else
                  2738
              else
                if key < 7045515513545 then
                  2738
                else
                  1218
          else
            if key < 7084830806597 then
              if key < 7048210064426 then
                if key < 7047173512077 then
                  1875
                else
                  82
              else
                if key < 7082981970103 then
                  746
                else
                  2585
            else
              if key < 7086932276365 then
                if key < 7086750329884 then
                  1393
                else
                  2332
              else
                if key < 7086957118207 then
                  1625
                else
                  2323
        else
          if key < 7106843893614 then
            if key < 7100911948036 then
              if key < 7100151040259 then
                if key < 7091885876152 then
                  2143
                else
                  1683
              else
                if key < 7100379577023 then
                  1700
                else
                  491
            else
              if key < 7104083325959 then
                if key < 7103970380134 then
                  2169
                else
                  1206
              else
                if key < 7105915165295 then
                  2264
                else
                  1399
          else
            if key < 7113992936520 then
              if key < 7108237829278 then
                if key < 7106849700278 then
                  2206
                else
                  217
              else
                if key < 7113131208022 then
                  2584
                else
                  654
            else
              if key < 7115347533961 then
                if key < 7114791177595 then
                  1503
                else
                  1713
              else
                if key < 7116007217853 then
                  2558
                else
                  2401
      else
        if key < 7193460619411 then
          if key < 7181247026021 then
            if key < 7128156566209 then
              if key < 7122274476978 then
                if key < 7121869054257 then
                  849
                else
                  1831
              else
                if key < 7127785360760 then
                  2285
                else
                  1887
            else
              if key < 7178873326971 then
                if key < 7178265049110 then
                  1212
                else
                  1728
              else
                if key < 7180977138472 then
                  1419
                else
                  1074
          else
            if key < 7189189915107 then
              if key < 7186118900726 then
                if key < 7181585270757 then
                  1866
                else
                  633
              else
                if key < 7187702192297 then
                  1157
                else
                  1605
            else
              if key < 7190468131017 then
                if key < 7189261286070 then
                  476
                else
                  2336
              else
                if key < 7191677866641 then
                  1070
                else
                  752
        else
          if key < 7265062229416 then
            if key < 7225607086913 then
              if key < 7222247959238 then
                if key < 7205938095597 then
                  1969
                else
                  2451
              else
                if key < 7222367102645 then
                  1791
                else
                  1543
            else
              if key < 7227016909666 then
                if key < 7226097536515 then
                  2651
                else
                  2064
              else
                if key < 7227400483352 then
                  1634
                else
                  1983
          else
            if key < 7274456418571 then
              if key < 7270438823720 then
                if key < 7268206667441 then
                  2070
                else
                  2320
              else
                if key < 7271998811014 then
                  2355
                else
                  1781
            else
              if key < 7280506893165 then
                if key < 7276775259796 then
                  1174
                else
                  1449
              else
                if key < 7291043897285 then
                  870
                else
                  631
    else
      if key < 7356961176961 then
        if key < 7317397976134 then
          if key < 7313062720047 then
            if key < 7297213821289 then
              if key < 7295621692609 then
                if key < 7295123225444 then
                  2644
                else
                  1861
              else
                if key < 7296886552757 then
                  207
                else
                  1723
            else
              if key < 7299297993457 then
                if key < 7299233658230 then
                  86
                else
                  2329
              else
                if key < 7300199944433 then
                  78
                else
                  2222
          else
            if key < 7317397975671 then
              if key < 7314653090951 then
                if key < 7314279545027 then
                  998
                else
                  2268
              else
                if key < 7315475361809 then
                  1613
                else
                  1644
            else
              if key < 7317397975705 then
                if key < 7317397975698 then
                  2743
                else
                  2743
              else
                if key < 7317397976007 then
                  2743
                else
                  2743
        else
          if key < 7340250810663 then
            if key < 7317397976195 then
              if key < 7317397976151 then
                if key < 7317397976148 then
                  2743
                else
                  2743
              else
                if key < 7317397976154 then
                  2743
                else
                  2743
            else
              if key < 7335060853334 then
                if key < 7331437221192 then
                  2743
                else
                  542
              else
                if key < 7336826869670 then
                  559
                else
                  380
          else
            if key < 7347991550548 then
              if key < 7344509948183 then
                if key < 7341988024639 then
                  942
                else
                  1439
              else
                if key < 7345963313638 then
                  2172
                else
                  1213
            else
              if key < 7351187127445 then
                if key < 7349081608633 then
                  1754
                else
                  2261
              else
                if key < 7351456856455 then
                  1654
                else
                  731
      else
        if key < 7380446912227 then
          if key < 7380446909735 then
            if key < 7371879279567 then
              if key < 7367227433833 then
                if key < 7359677098654 then
                  2072
                else
                  1278
              else
                if key < 7368241751202 then
                  272
                else
                  788
            else
              if key < 7376272409566 then
                if key < 7374115931548 then
                  648
                else
                  1987
              else
                if key < 7379844470596 then
                  112
                else
                  1727
          else
            if key < 7380446911923 then
              if key < 7380446909779 then
                if key < 7380446909740 then
                  2754
                else
                  2753
              else
                if key < 7380446911285 then
                  2757
                else
                  2750
            else
              if key < 7380446912008 then
                if key < 7380446911991 then
                  2752
                else
                  2760
              else
                if key < 7380446912023 then
                  2758
                else
                  2755
        else
          if key < 7390481548351 then
            if key < 7390481548259 then
              if key < 7381051416607 then
                if key < 7380446912229 then
                  2759
                else
                  2751
              else
                if key < 7389908483365 then
                  2231
                else
                  394
            else
              if key < 7390481548266 then
                if key < 7390481548264 then
                  2733
                else
                  2733
              else
                if key < 7390481548326 then
                  2733
                else
                  2733
          else
            if key < 7390858529014 then
              if key < 7390481548355 then
                if key < 7390481548354 then
                  2733
                else
                  2733
              else
                if key < 7390481548364 then
                  2733
                else
                  2733
            else
              if key < 7396926900958 then
                if key < 7395538724861 then
                  1336
                else
                  2163
              else
                if key < 7397052491740 then
                  163
                else
                  1943
  else
    if key < 7901237455815 then
      if key < 7808401470201 then
        if key < 7460708731921 then
          if key < 7410440025730 then
            if key < 7405618267104 then
              if key < 7405618267016 then
                if key < 7405618267014 then
                  2730
                else
                  2730
              else
                if key < 7405618267076 then
                  2730
                else
                  2730
            else
              if key < 7405618267114 then
                if key < 7405618267105 then
                  2730
                else
                  2730
              else
                if key < 7405808272384 then
                  2730
                else
                  1442
          else
            if key < 7459158340964 then
              if key < 7414338913010 then
                if key < 7410492372946 then
                  2533
                else
                  1080
              else
                if key < 7455049696471 then
                  2476
                else
                  618
            else
              if key < 7459865503713 then
                if key < 7459807764476 then
                  1990
                else
                  2129
              else
                if key < 7460431196278 then
                  2306
                else
                  323
        else
          if key < 7799233760848 then
            if key < 7794662443944 then
              if key < 7463214500883 then
                if key < 7462298740964 then
                  1930
                else
                  1891
              else
                if key < 7463663634961 then
                  1934
                else
                  1642
            else
              if key < 7797959834619 then
                if key < 7795249274641 then
                  2667
                else
                  1750
              else
                if key < 7798920014578 then
                  1964
                else
                  1342
          else
            if key < 7807172591582 then
              if key < 7805924549861 then
                if key < 7805618095536 then
                  2422
                else
                  591
              else
                if key < 7806941067553 then
                  636
                else
                  316
            else
              if key < 7808401470139 then
                if key < 7808401470134 then
                  605
                else
                  2737
              else
                if key < 7808401470141 then
                  2737
                else
                  2737
      else
        if key < 7866326634514 then
          if key < 7866319079785 then
            if key < 7808401470239 then
              if key < 7808401470229 then
                if key < 7808401470226 then
                  2737
                else
                  2737
              else
                if key < 7808401470230 then
                  2737
                else
                  2737
            else
              if key < 7854383930733 then
                if key < 7810456221152 then
                  2737
                else
                  1441
              else
                if key < 7863051508696 then
                  1162
                else
                  1096
          else
            if key < 7866324330761 then
              if key < 7866319502144 then
                if key < 7866319486210 then
                  2811
                else
                  2809
              else
                if key < 7866319622832 then
                  2808
                else
                  2812
            else
              if key < 7866326535698 then
                if key < 7866326322941 then
                  2805
                else
                  2807
              else
                if key < 7866326590184 then
                  2815
                else
                  2813
        else
          if key < 7878254815821 then
            if key < 7868000159721 then
              if key < 7866327279952 then
                if key < 7866327274617 then
                  2810
                else
                  2814
              else
                if key < 7866646622166 then
                  2806
                else
                  2157
            else
              if key < 7869798697422 then
                if key < 7868747768386 then
                  1221
                else
                  541
              else
                if key < 7869954905086 then
                  1888
                else
                  2545
          else
            if key < 7885238003522 then
              if key < 7884879092732 then
                if key < 7880074794345 then
                  655
                else
                  424
              else
                if key < 7885201443494 then
                  2099
                else
                  2600
            else
              if key < 7890451294178 then
                if key < 7888100024860 then
                  2224
                else
                  733
              else
                if key < 7898233341913 then
                  922
                else
                  2003
    else
      if key < 8051893686477 then
        if key < 7968592505832 then
          if key < 7923004563676 then
            if key < 7913724044421 then
              if key < 7908735610347 then
                if key < 7907258061511 then
                  1040
                else
                  1345
              else
                if key < 7909719669422 then
                  1834
                else
                  2046
            else
              if key < 7916633616788 then
                if key < 7914505945680 then
                  2562
                else
                  1865
              else
                if key < 7920372787992 then
                  1052
                else
                  1152
          else
            if key < 7925013793183 then
              if key < 7923452805508 then
                if key < 7923233063795 then
                  920
                else
                  1191
              else
                if key < 7925013793180 then
                  709
                else
                  2711
            else
              if key < 7925028872410 then
                if key < 7925013793184 then
                  2711
                else
                  2711
              else
                if key < 7927786841829 then
                  1314
                else
                  2107
        else
          if key < 7991595565029 then
            if key < 7978414222390 then
              if key < 7968979729882 then
                if key < 7968678162361 then
                  706
                else
                  180
              else
                if key < 7969278010391 then
                  1308
                else
                  825
            else
              if key < 7985334892288 then
                if key < 7982234204567 then
                  484
                else
                  1709
              else
                if key < 7991548508315 then
                  2326
                else
                  2252
          else
            if key < 8031177854316 then
              if key < 7992375169195 then
                if key < 7992349249321 then
                  1179
                else
                  1510
              else
                if key < 8031146258990 then
                  2618
                else
                  377
            else
              if key < 8040317985728 then
                if key < 8034854371509 then
                  1627
                else
                  1149
              else
                if key < 8043299040410 then
                  901
                else
                  2034
      else
        if key < 8100326322320 then
          if key < 8070155198635 then
            if key < 8058707291179 then
              if key < 8053110011130 then
                if key < 8051932855913 then
                  740
                else
                  2032
              else
                if key < 8053812940440 then
                  846
                else
                  1231
            else
              if key < 8066982976977 then
                if key < 8061419736946 then
                  818
                else
                  2221
              else
                if key < 8068370924553 then
                  256
                else
                  498
          else
            if key < 8077666849742 then
              if key < 8076042100733 then
                if key < 8075811839338 then
                  2358
                else
                  1200
              else
                if key < 8077501148886 then
                  153
                else
                  125
            else
              if key < 8094193449601 then
                if key < 8077829278459 then
                  1501
                else
                  1604
              else
                if key < 8098905383964 then
                  492
                else
                  1395
        else
          if key < 8145682006019 then
            if key < 8130938527902 then
              if key < 8119612706444 then
                if key < 8112400173778 then
                  1092
                else
                  2229
              else
                if key < 8130569712915 then
                  2663
                else
                  774
            else
              if key < 8143025842116 then
                if key < 8131326833051 then
                  1098
                else
                  864
              else
                if key < 8143037797602 then
                  1907
                else
                  1915
          else
            if key < 8160050147171 then
              if key < 8157610288382 then
                if key < 8150108185272 then
                  1611
                else
                  508
              else
                if key < 8159098564559 then
                  1056
                else
                  2543
            else
              if key < 8175138532169 then
                if key < 8171851682732 then
                  1036
                else
                  2004
              else
                if key < 8211216670669 then
                  1991
                else
                  427

private def bucket6 (key : Nat) : Nat :=
  if key < 8821623266353 then
    if key < 8438791137017 then
      if key < 8282849790804 then
        if key < 8260972315036 then
          if key < 8250162368392 then
            if key < 8225612977445 then
              if key < 8223373270920 then
                if key < 8222806508777 then
                  1204
                else
                  549
              else
                if key < 8223479730984 then
                  157
                else
                  1426
            else
              if key < 8231038713692 then
                if key < 8230074497080 then
                  674
                else
                  1136
              else
                if key < 8246990418317 then
                  1295
                else
                  2060
          else
            if key < 8254288128696 then
              if key < 8250874255880 then
                if key < 8250516361303 then
                  891
                else
                  960
              else
                if key < 8252737474080 then
                  1585
                else
                  2619
            else
              if key < 8258708753384 then
                if key < 8254305504880 then
                  1668
                else
                  1599
              else
                if key < 8259175904802 then
                  2546
                else
                  1055
        else
          if key < 8261489773029 then
            if key < 8261489772580 then
              if key < 8261489772572 then
                if key < 8261489772546 then
                  2467
                else
                  2739
              else
                if key < 8261489772573 then
                  2739
                else
                  2739
            else
              if key < 8261489773023 then
                if key < 8261489773009 then
                  2739
                else
                  2739
              else
                if key < 8261489773026 then
                  2739
                else
                  2739
          else
            if key < 8282849782402 then
              if key < 8272434729276 then
                if key < 8261489773070 then
                  2739
                else
                  2739
              else
                if key < 8273107274273 then
                  182
                else
                  121
            else
              if key < 8282849783078 then
                if key < 8282849783052 then
                  2767
                else
                  2765
              else
                if key < 8282849783271 then
                  2764
                else
                  2768
      else
        if key < 8329972376836 then
          if key < 8289216657705 then
            if key < 8282849795514 then
              if key < 8282849794332 then
                if key < 8282849793991 then
                  2761
                else
                  2763
              else
                if key < 8282849794419 then
                  2771
                else
                  2769
            else
              if key < 8283770639919 then
                if key < 8282849795522 then
                  2770
                else
                  2762
              else
                if key < 8286306824483 then
                  1392
                else
                  1172
          else
            if key < 8297565297616 then
              if key < 8291782979269 then
                if key < 8291487973602 then
                  1142
                else
                  2690
              else
                if key < 8295454381676 then
                  1794
                else
                  365
            else
              if key < 8303494833796 then
                if key < 8303168388484 then
                  1950
                else
                  2074
              else
                if key < 8328957353684 then
                  673
                else
                  528
        else
          if key < 8348892116759 then
            if key < 8348892116296 then
              if key < 8342339112978 then
                if key < 8333829623520 then
                  1369
                else
                  1779
              else
                if key < 8347457848239 then
                  994
                else
                  374
            else
              if key < 8348892116330 then
                if key < 8348892116322 then
                  2742
                else
                  2742
              else
                if key < 8348892116632 then
                  2742
                else
                  2742
          else
            if key < 8348892116820 then
              if key < 8348892116776 then
                if key < 8348892116773 then
                  2742
                else
                  2742
              else
                if key < 8348892116779 then
                  2742
                else
                  2742
            else
              if key < 8358248899864 then
                if key < 8357781557392 then
                  2742
                else
                  423
              else
                if key < 8358529513817 then
                  1259
                else
                  747
    else
      if key < 8489272975671 then
        if key < 8458759331482 then
          if key < 8442523558809 then
            if key < 8440889423516 then
              if key < 8440108705827 then
                if key < 8439752998704 then
                  778
                else
                  866
              else
                if key < 8440776674260 then
                  1010
                else
                  1072
            else
              if key < 8442523558805 then
                if key < 8441855027596 then
                  832
                else
                  1436
              else
                if key < 8442523558808 then
                  2714
                else
                  2714
          else
            if key < 8448616081472 then
              if key < 8446608522072 then
                if key < 8442524788096 then
                  2714
                else
                  280
              else
                if key < 8447542145669 then
                  2402
                else
                  419
            else
              if key < 8449881669330 then
                if key < 8449188735523 then
                  72
                else
                  2173
              else
                if key < 8450662335553 then
                  1936
                else
                  598
        else
          if key < 8482090777789 then
            if key < 8474067623097 then
              if key < 8463519677227 then
                if key < 8463420141763 then
                  2041
                else
                  2365
              else
                if key < 8463699349514 then
                  1766
                else
                  194
            else
              if key < 8480368003492 then
                if key < 8479949364573 then
                  1836
                else
                  728
              else
                if key < 8481612848710 then
                  70
                else
                  69
          else
            if key < 8486493336991 then
              if key < 8486163451926 then
                if key < 8485275758167 then
                  202
                else
                  2350
              else
                if key < 8486245720119 then
                  1658
                else
                  593
            else
              if key < 8488838348882 then
                if key < 8487075436805 then
                  1556
                else
                  2473
              else
                if key < 8489268682210 then
                  2649
                else
                  2356
      else
        if key < 8525168217633 then
          if key < 8489272976195 then
            if key < 8489272976134 then
              if key < 8489272975698 then
                if key < 8489272975697 then
                  2746
                else
                  2746
              else
                if key < 8489272976007 then
                  2746
                else
                  2746
            else
              if key < 8489272976151 then
                if key < 8489272976148 then
                  2746
                else
                  2746
              else
                if key < 8489272976154 then
                  2746
                else
                  2746
          else
            if key < 8494791279028 then
              if key < 8489629965823 then
                if key < 8489554027769 then
                  2746
                else
                  384
              else
                if key < 8491041579586 then
                  1330
                else
                  73
            else
              if key < 8509112156970 then
                if key < 8497086978539 then
                  1493
                else
                  847
              else
                if key < 8521332256919 then
                  382
                else
                  2259
        else
          if key < 8725492278522 then
            if key < 8535905432223 then
              if key < 8531907376113 then
                if key < 8530534115204 then
                  296
                else
                  2258
              else
                if key < 8534018138684 then
                  908
                else
                  1829
            else
              if key < 8719208051684 then
                if key < 8707053990763 then
                  2438
                else
                  1199
              else
                if key < 8724236596279 then
                  1982
                else
                  1928
          else
            if key < 8806253079172 then
              if key < 8801947476017 then
                if key < 8726645246670 then
                  506
                else
                  401
              else
                if key < 8802091341347 then
                  802
                else
                  1863
            else
              if key < 8816033858022 then
                if key < 8806510657227 then
                  2468
                else
                  1089
              else
                if key < 8820991832928 then
                  2197
                else
                  1731
  else
    if key < 9049576920857 then
      if key < 8919754088176 then
        if key < 8882533460114 then
          if key < 8860914514721 then
            if key < 8838833611389 then
              if key < 8832222058054 then
                if key < 8825137360507 then
                  260
                else
                  786
              else
                if key < 8835899188791 then
                  996
                else
                  270
            else
              if key < 8840543901151 then
                if key < 8840472059552 then
                  367
                else
                  201
              else
                if key < 8858848566202 then
                  2635
                else
                  66
          else
            if key < 8870211979413 then
              if key < 8866338736316 then
                if key < 8864666623953 then
                  551
                else
                  2176
              else
                if key < 8867539657151 then
                  2436
                else
                  701
            else
              if key < 8871836783239 then
                if key < 8870404661902 then
                  2653
                else
                  895
              else
                if key < 8879245919770 then
                  945
                else
                  1857
        else
          if key < 8898211606505 then
            if key < 8886257494822 then
              if key < 8885763560663 then
                if key < 8883110888779 then
                  765
                else
                  1287
              else
                if key < 8885769673509 then
                  2654
                else
                  2398
            else
              if key < 8894822027846 then
                if key < 8886263912264 then
                  176
                else
                  1296
              else
                if key < 8897800613019 then
                  1813
                else
                  1565
          else
            if key < 8908261166839 then
              if key < 8907009599742 then
                if key < 8898509025952 then
                  1799
                else
                  2348
              else
                if key < 8907025713992 then
                  1470
                else
                  2368
            else
              if key < 8914704150964 then
                if key < 8913980335388 then
                  2322
                else
                  2293
              else
                if key < 8914996857640 then
                  1167
                else
                  2196
      else
        if key < 9014045788539 then
          if key < 8981554503336 then
            if key < 8938198493183 then
              if key < 8934476696161 then
                if key < 8920670642380 then
                  1166
                else
                  227
              else
                if key < 8934871782640 then
                  823
                else
                  230
            else
              if key < 8978738697171 then
                if key < 8977455413165 then
                  1117
                else
                  1293
              else
                if key < 8978800219720 then
                  2156
                else
                  2673
          else
            if key < 8992545179338 then
              if key < 8991006791177 then
                if key < 8984754603345 then
                  2181
                else
                  2113
              else
                if key < 8991061459770 then
                  1533
                else
                  2086
            else
              if key < 9011359029302 then
                if key < 8994083076457 then
                  2576
                else
                  1659
              else
                if key < 9012293388196 then
                  322
                else
                  1974
        else
          if key < 9030598029190 then
            if key < 9025935193077 then
              if key < 9014487582730 then
                if key < 9014056506395 then
                  1656
                else
                  173
              else
                if key < 9023635130683 then
                  68
                else
                  2005
            else
              if key < 9028970475710 then
                if key < 9026700594915 then
                  1401
                else
                  500
              else
                if key < 9028976686513 then
                  704
                else
                  984
          else
            if key < 9035074350545 then
              if key < 9031109232713 then
                if key < 9031023850666 then
                  1564
                else
                  2571
              else
                if key < 9031756666108 then
                  76
                else
                  545
            else
              if key < 9038829233665 then
                if key < 9035365943321 then
                  222
                else
                  74
              else
                if key < 9046744597226 then
                  71
                else
                  2321
    else
      if key < 9105483913651 then
        if key < 9092874126451 then
          if key < 9074515948632 then
            if key < 9055025844491 then
              if key < 9053768342101 then
                if key < 9050188607276 then
                  2158
                else
                  1195
              else
                if key < 9053849426645 then
                  1820
                else
                  2274
            else
              if key < 9067730104578 then
                if key < 9065047541072 then
                  1201
                else
                  1717
              else
                if key < 9073867951779 then
                  741
                else
                  1532
          else
            if key < 9089254129941 then
              if key < 9088771841801 then
                if key < 9088518869771 then
                  2640
                else
                  196
              else
                if key < 9088837295507 then
                  1712
                else
                  75
            else
              if key < 9092874126389 then
                if key < 9092874126384 then
                  67
                else
                  2732
              else
                if key < 9092874126391 then
                  2732
                else
                  2732
        else
          if key < 9104217717559 then
            if key < 9092874126489 then
              if key < 9092874126479 then
                if key < 9092874126476 then
                  2732
                else
                  2732
              else
                if key < 9092874126480 then
                  2732
                else
                  2732
            else
              if key < 9100786766642 then
                if key < 9099631956739 then
                  2732
                else
                  1643
              else
                if key < 9103042881490 then
                  2061
                else
                  777
          else
            if key < 9105483913205 then
              if key < 9105483913197 then
                if key < 9105363425369 then
                  1976
                else
                  1716
              else
                if key < 9105483913198 then
                  2745
                else
                  2745
            else
              if key < 9105483913634 then
                if key < 9105483913507 then
                  2745
                else
                  2745
              else
                if key < 9105483913648 then
                  2745
                else
                  2745
      else
        if key < 9962234073547 then
          if key < 9110518184665 then
            if key < 9108502276222 then
              if key < 9105483913695 then
                if key < 9105483913654 then
                  2745
                else
                  2745
              else
                if key < 9105604814571 then
                  2745
                else
                  2220
            else
              if key < 9110518184652 then
                if key < 9110518184651 then
                  2152
                else
                  2719
              else
                if key < 9110518184653 then
                  2719
                else
                  2719
          else
            if key < 9111482536396 then
              if key < 9110518184671 then
                if key < 9110518184670 then
                  2719
                else
                  2719
              else
                if key < 9110518184672 then
                  2719
                else
                  2719
            else
              if key < 9121480770505 then
                if key < 9111493005839 then
                  2522
                else
                  1069
              else
                if key < 9954315258992 then
                  312
                else
                  1778
        else
          if key < 9975117940289 then
            if key < 9969410874272 then
              if key < 9965065017298 then
                if key < 9964743923851 then
                  822
                else
                  2528
              else
                if key < 9965178782297 then
                  1715
                else
                  2092
            else
              if key < 9972770358213 then
                if key < 9970588978832 then
                  1387
                else
                  2493
              else
                if key < 9974876746385 then
                  1090
                else
                  2552
          else
            if key < 9990733270953 then
              if key < 9984282560652 then
                if key < 9984234790417 then
                  621
                else
                  2586
              else
                if key < 9985882965276 then
                  2513
                else
                  2008
            else
              if key < 10004169013233 then
                if key < 10000992072441 then
                  1684
                else
                  1407
              else
                if key < 10006049040044 then
                  1086
                else
                  1935

private def bucket7 (key : Nat) : Nat :=
  if key < 10596765798866 then
    if key < 10199444166294 then
      if key < 10094861949729 then
        if key < 10061324635804 then
          if key < 10038108686335 then
            if key < 10019186567742 then
              if key < 10016647302791 then
                if key < 10016567727529 then
                  2572
                else
                  1740
              else
                if key < 10016803816139 then
                  1400
                else
                  1093
            else
              if key < 10026970380179 then
                if key < 10020037914551 then
                  1277
                else
                  986
              else
                if key < 10027376623169 then
                  1216
                else
                  1849
          else
            if key < 10043793193505 then
              if key < 10042181856964 then
                if key < 10042044548947 then
                  1208
                else
                  353
              else
                if key < 10043789732917 then
                  1933
                else
                  2342
            else
              if key < 10044583076661 then
                if key < 10044152257398 then
                  399
                else
                  2428
              else
                if key < 10056612356690 then
                  1649
                else
                  1539
        else
          if key < 10080278061427 then
            if key < 10080277780085 then
              if key < 10080277763191 then
                if key < 10079795520667 then
                  1774
                else
                  167
              else
                if key < 10080277779448 then
                  2789
                else
                  2787
            else
              if key < 10080277973230 then
                if key < 10080277784913 then
                  2786
                else
                  2790
              else
                if key < 10080278052917 then
                  2783
                else
                  2785
          else
            if key < 10081136455895 then
              if key < 10080278065380 then
                if key < 10080278063607 then
                  2793
                else
                  2791
              else
                if key < 10080278090984 then
                  2788
                else
                  2792
            else
              if key < 10085395150482 then
                if key < 10083840954346 then
                  2302
                else
                  464
              else
                if key < 10091388239335 then
                  268
                else
                  2503
      else
        if key < 10166400661071 then
          if key < 10138510376046 then
            if key < 10133635852695 then
              if key < 10099387571635 then
                if key < 10095612349336 then
                  639
                else
                  980
              else
                if key < 10099593639891 then
                  418
                else
                  2377
            else
              if key < 10136980259084 then
                if key < 10136496006492 then
                  1129
                else
                  1171
              else
                if key < 10138508938667 then
                  149
                else
                  1733
          else
            if key < 10155817024305 then
              if key < 10150675041735 then
                if key < 10138593322234 then
                  161
                else
                  1803
              else
                if key < 10151153999309 then
                  2480
                else
                  2395
            else
              if key < 10159989309555 then
                if key < 10158800168963 then
                  2570
                else
                  770
              else
                if key < 10164412822441 then
                  243
                else
                  288
        else
          if key < 10174939638082 then
            if key < 10174939626802 then
              if key < 10167709282267 then
                if key < 10167076034139 then
                  957
                else
                  524
              else
                if key < 10174939626152 then
                  328
                else
                  2767
            else
              if key < 10174939627021 then
                if key < 10174939626828 then
                  2765
                else
                  2764
              else
                if key < 10174939634554 then
                  2768
                else
                  2761
          else
            if key < 10174939639272 then
              if key < 10174939638240 then
                if key < 10174939638169 then
                  2771
                else
                  2769
              else
                if key < 10174939639264 then
                  2766
                else
                  2770
            else
              if key < 10189261870107 then
                if key < 10179949837713 then
                  2762
                else
                  2496
              else
                if key < 10198690298014 then
                  2612
                else
                  1475
    else
      if key < 10538591911982 then
        if key < 10244576833207 then
          if key < 10210735399426 then
            if key < 10207102808994 then
              if key < 10205720978316 then
                if key < 10200033511166 then
                  314
                else
                  1196
              else
                if key < 10206450414448 then
                  1583
                else
                  2429
            else
              if key < 10209283901016 then
                if key < 10209092843065 then
                  1769
                else
                  1759
              else
                if key < 10210017819642 then
                  1427
                else
                  1839
          else
            if key < 10240288638084 then
              if key < 10233622410765 then
                if key < 10216704840263 then
                  976
                else
                  1869
              else
                if key < 10236972079820 then
                  2202
                else
                  1286
            else
              if key < 10240365408242 then
                if key < 10240337291070 then
                  718
                else
                  824
              else
                if key < 10243933924309 then
                  1209
                else
                  1885
        else
          if key < 10280195967459 then
            if key < 10259434255233 then
              if key < 10255843957595 then
                if key < 10248233545077 then
                  2521
                else
                  938
              else
                if key < 10258004541786 then
                  1050
                else
                  1471
            else
              if key < 10273086361954 then
                if key < 10267278700491 then
                  2236
                else
                  379
              else
                if key < 10275740830352 then
                  923
                else
                  1095
          else
            if key < 10351295376017 then
              if key < 10347612729014 then
                if key < 10347397727110 then
                  2136
                else
                  1440
              else
                if key < 10347977369944 then
                  2056
                else
                  2490
            else
              if key < 10365506165238 then
                if key < 10354416821308 then
                  892
                else
                  1111
              else
                if key < 10366959742729 then
                  2155
                else
                  1332
      else
        if key < 10563397627690 then
          if key < 10543021038634 then
            if key < 10542150119652 then
              if key < 10542133041930 then
                if key < 10542082238855 then
                  852
                else
                  28
              else
                if key < 10542135033682 then
                  26
                else
                  25
            else
              if key < 10542987633257 then
                if key < 10542738610830 then
                  29
                else
                  22
              else
                if key < 10543014227897 then
                  24
                else
                  32
          else
            if key < 10547379988882 then
              if key < 10543106592797 then
                if key < 10543026579898 then
                  30
                else
                  27
              else
                if key < 10543107259732 then
                  31
                else
                  23
            else
              if key < 10561334329095 then
                if key < 10557059448529 then
                  856
                else
                  264
              else
                if key < 10562478880692 then
                  2683
                else
                  762
        else
          if key < 10586684950960 then
            if key < 10577127310567 then
              if key < 10564104715142 then
                if key < 10563458116597 then
                  910
                else
                  2054
              else
                if key < 10572586205179 then
                  1203
                else
                  966
            else
              if key < 10583025036488 then
                if key < 10578398989607 then
                  716
                else
                  1978
              else
                if key < 10585995439740 then
                  2190
                else
                  1386
          else
            if key < 10594346905195 then
              if key < 10592886997010 then
                if key < 10592496841191 then
                  2037
                else
                  2219
              else
                if key < 10592979915972 then
                  868
                else
                  1999
            else
              if key < 10596478636933 then
                if key < 10596478636930 then
                  516
                else
                  2713
              else
                if key < 10596478636934 then
                  2713
                else
                  2713
  else
    if key < 10827062134815 then
      if key < 10732818998241 then
        if key < 10716709711453 then
          if key < 10624361240819 then
            if key < 10615154506758 then
              if key < 10610460229763 then
                if key < 10599092723989 then
                  263
                else
                  2164
              else
                if key < 10614720479014 then
                  1253
                else
                  653
            else
              if key < 10616107651473 then
                if key < 10615926423035 then
                  817
                else
                  1239
              else
                if key < 10616354360864 then
                  1505
                else
                  1558
          else
            if key < 10714344651319 then
              if key < 10630044651180 then
                if key < 10627030381954 then
                  2666
                else
                  2603
              else
                if key < 10714312858164 then
                  2297
                else
                  1000
            else
              if key < 10716446213834 then
                if key < 10715603628363 then
                  692
                else
                  466
              else
                if key < 10716703682984 then
                  1753
                else
                  1883
        else
          if key < 10728538755536 then
            if key < 10728537337928 then
              if key < 10728537253457 then
                if key < 10725190981611 then
                  381
                else
                  554
              else
                if key < 10728537334742 then
                  2800
                else
                  2798
            else
              if key < 10728538702088 then
                if key < 10728537362066 then
                  2797
                else
                  2801
              else
                if key < 10728538744639 then
                  2796
                else
                  2804
          else
            if key < 10729165362117 then
              if key < 10728538892423 then
                if key < 10728538764402 then
                  2802
                else
                  2799
              else
                if key < 10728538893490 then
                  2803
                else
                  2795
            else
              if key < 10731302384778 then
                if key < 10729620912138 then
                  229
                else
                  1462
              else
                if key < 10732232049455 then
                  1268
                else
                  282
      else
        if key < 10777659466304 then
          if key < 10752217230860 then
            if key < 10743536022426 then
              if key < 10736722376486 then
                if key < 10734995959728 then
                  840
                else
                  2078
              else
                if key < 10740861652829 then
                  2486
                else
                  1609
            else
              if key < 10744515326053 then
                if key < 10744111982990 then
                  1931
                else
                  2512
              else
                if key < 10751569074480 then
                  1119
                else
                  1830
          else
            if key < 10768968579108 then
              if key < 10752971987055 then
                if key < 10752464186433 then
                  1254
                else
                  2260
              else
                if key < 10760786865821 then
                  1260
                else
                  1745
            else
              if key < 10769503236133 then
                if key < 10769491353869 then
                  108
                else
                  1509
              else
                if key < 10774691862922 then
                  686
                else
                  2160
        else
          if key < 10819464502648 then
            if key < 10800630142420 then
              if key < 10784202868366 then
                if key < 10782086858336 then
                  2566
                else
                  2466
              else
                if key < 10785714579769 then
                  1113
                else
                  1054
            else
              if key < 10811958368027 then
                if key < 10811911025266 then
                  2243
                else
                  1446
              else
                if key < 10813250559041 then
                  619
                else
                  1305
          else
            if key < 10823756704227 then
              if key < 10820778452441 then
                if key < 10820084403309 then
                  2351
                else
                  808
              else
                if key < 10821072883323 then
                  804
                else
                  100
            else
              if key < 10826810963197 then
                if key < 10823884560421 then
                  850
                else
                  1699
              else
                if key < 10826847217101 then
                  181
                else
                  1502
    else
      if key < 10974932741677 then
        if key < 10936409975708 then
          if key < 10905098267080 then
            if key < 10859024568239 then
              if key < 10844999553797 then
                if key < 10843621657705 then
                  914
                else
                  2244
              else
                if key < 10845668313889 then
                  1793
                else
                  574
            else
              if key < 10898790849039 then
                if key < 10859107788241 then
                  1432
                else
                  1686
              else
                if key < 10901250563471 then
                  831
                else
                  745
          else
            if key < 10922440649704 then
              if key < 10915420376932 then
                if key < 10915391837690 then
                  1133
                else
                  2396
              else
                if key < 10920246238847 then
                  1806
                else
                  1272
            else
              if key < 10932561923889 then
                if key < 10927452528601 then
                  188
                else
                  1280
              else
                if key < 10934650151345 then
                  1619
                else
                  273
        else
          if key < 10957905602759 then
            if key < 10939711143196 then
              if key < 10938349048985 then
                if key < 10936639986151 then
                  1350
                else
                  1639
              else
                if key < 10939424524042 then
                  992
                else
                  952
            else
              if key < 10951017802891 then
                if key < 10942899793573 then
                  278
                else
                  1538
              else
                if key < 10951922524790 then
                  2029
                else
                  761
          else
            if key < 10971880610447 then
              if key < 10968719940354 then
                if key < 10968402224790 then
                  2397
                else
                  1844
              else
                if key < 10968771068990 then
                  454
                else
                  1048
            else
              if key < 10973738467388 then
                if key < 10972372619476 then
                  2298
                else
                  848
              else
                if key < 10974409832597 then
                  1591
                else
                  520
      else
        if key < 10995805434734 then
          if key < 10995805123198 then
            if key < 10977029419788 then
              if key < 10975539427696 then
                if key < 10975115608095 then
                  2150
                else
                  2239
              else
                if key < 10975841441103 then
                  1256
                else
                  250
            else
              if key < 10979518677388 then
                if key < 10977034443419 then
                  141
                else
                  1921
              else
                if key < 10995805106941 then
                  1968
                else
                  2789
          else
            if key < 10995805396667 then
              if key < 10995805128663 then
                if key < 10995805123835 then
                  2787
                else
                  2786
              else
                if key < 10995805316980 then
                  2790
                else
                  2783
            else
              if key < 10995805407357 then
                if key < 10995805405177 then
                  2785
                else
                  2793
              else
                if key < 10995805409130 then
                  2791
                else
                  2788
        else
          if key < 10999923464165 then
            if key < 10997201841982 then
              if key < 10996560401489 then
                if key < 10995805434948 then
                  2792
                else
                  2784
              else
                if key < 10996676344744 then
                  2578
                else
                  711
            else
              if key < 10997701305526 then
                if key < 10997541130526 then
                  1018
                else
                  2024
              else
                if key < 10997732581577 then
                  2540
                else
                  1843
          else
            if key < 11007456755285 then
              if key < 11004265514888 then
                if key < 11004252389705 then
                  803
                else
                  103
              else
                if key < 11006873855654 then
                  1582
                else
                  1893
            else
              if key < 11015050657679 then
                if key < 11012604616729 then
                  1034
                else
                  1150
              else
                if key < 11019016684632 then
                  352
                else
                  2380

private def bucket8 (key : Nat) : Nat :=
  if key < 11877165685559 then
    if key < 11273572451772 then
      if key < 11190969829576 then
        if key < 11151407491771 then
          if key < 11089130110401 then
            if key < 11082834125707 then
              if key < 11043861547933 then
                if key < 11042376264917 then
                  529
                else
                  1542
              else
                if key < 11080781674588 then
                  719
                else
                  1662
            else
              if key < 11087551916132 then
                if key < 11087385024722 then
                  331
                else
                  2548
              else
                if key < 11088350337258 then
                  221
                else
                  2474
          else
            if key < 11105796649808 then
              if key < 11091843491769 then
                if key < 11090766960079 then
                  292
                else
                  1187
              else
                if key < 11105011489227 then
                  357
                else
                  2691
            else
              if key < 11148568576677 then
                if key < 11148566038170 then
                  1483
                else
                  276
              else
                if key < 11149357566022 then
                  1132
                else
                  2617
        else
          if key < 11166189237095 then
            if key < 11160432702201 then
              if key < 11156391920664 then
                if key < 11155874563983 then
                  561
                else
                  2120
              else
                if key < 11159858041946 then
                  144
                else
                  102
            else
              if key < 11162490675351 then
                if key < 11162381513423 then
                  1222
                else
                  1551
              else
                if key < 11165191048066 then
                  389
                else
                  1020
          else
            if key < 11188162767798 then
              if key < 11182331865329 then
                if key < 11175076979616 then
                  175
                else
                  623
              else
                if key < 11183619735728 then
                  2177
                else
                  2392
            else
              if key < 11190969829514 then
                if key < 11190969829509 then
                  904
                else
                  2729
              else
                if key < 11190969829516 then
                  2729
                else
                  2729
      else
        if key < 11219368914478 then
          if key < 11202665440923 then
            if key < 11190969829614 then
              if key < 11190969829604 then
                if key < 11190969829601 then
                  2729
                else
                  2729
              else
                if key < 11190969829605 then
                  2729
                else
                  2729
            else
              if key < 11197596502451 then
                if key < 11195611672570 then
                  2729
                else
                  2290
              else
                if key < 11198230726929 then
                  526
                else
                  2443
          else
            if key < 11205247919413 then
              if key < 11203451879440 then
                if key < 11203194850597 then
                  147
                else
                  1116
              else
                if key < 11204950320654 then
                  223
                else
                  1635
            else
              if key < 11210868680236 then
                if key < 11206807962320 then
                  2657
                else
                  1523
              else
                if key < 11218671302619 then
                  1626
                else
                  1354
        else
          if key < 11273572439328 then
            if key < 11264252601023 then
              if key < 11225507092108 then
                if key < 11219599176828 then
                  1506
                else
                  235
              else
                if key < 11263167048983 then
                  1666
                else
                  2393
            else
              if key < 11269793805884 then
                if key < 11265020376330 then
                  1714
                else
                  2509
              else
                if key < 11273572438652 then
                  1881
                else
                  2767
          else
            if key < 11273572450582 then
              if key < 11273572447054 then
                if key < 11273572439521 then
                  2764
                else
                  2768
              else
                if key < 11273572450241 then
                  2761
                else
                  2763
            else
              if key < 11273572450740 then
                if key < 11273572450669 then
                  2771
                else
                  2769
              else
                if key < 11273572451764 then
                  2766
                else
                  2770
    else
      if key < 11728683443978 then
        if key < 11685342360505 then
          if key < 11624553576677 then
            if key < 11278299573648 then
              if key < 11274568469483 then
                if key < 11273663135426 then
                  2762
                else
                  876
              else
                if key < 11278285385765 then
                  2605
                else
                  1402
            else
              if key < 11617721724113 then
                if key < 11614002585041 then
                  760
                else
                  137
              else
                if key < 11619972958786 then
                  2383
                else
                  514
          else
            if key < 11664197711489 then
              if key < 11659758720241 then
                if key < 11624603638711 then
                  564
                else
                  1789
              else
                if key < 11662864545694 then
                  2066
                else
                  88
            else
              if key < 11678352430244 then
                if key < 11676746963007 then
                  833
                else
                  2539
              else
                if key < 11678921255239 then
                  1726
                else
                  2103
        else
          if key < 11705972237914 then
            if key < 11700081715110 then
              if key < 11692439896514 then
                if key < 11685405823180 then
                  298
                else
                  1154
              else
                if key < 11699509557978 then
                  2193
                else
                  702
            else
              if key < 11705130556801 then
                if key < 11701505148885 then
                  1398
                else
                  321
              else
                if key < 11705733780353 then
                  2639
                else
                  948
          else
            if key < 11715144380230 then
              if key < 11714036778269 then
                if key < 11713216613089 then
                  2504
                else
                  2256
              else
                if key < 11714513258664 then
                  1313
                else
                  573
            else
              if key < 11727411075679 then
                if key < 11716879134815 then
                  581
                else
                  1101
              else
                if key < 11728617045195 then
                  2563
                else
                  632
      else
        if key < 11792860118942 then
          if key < 11767859534859 then
            if key < 11759294788648 then
              if key < 11738966968057 then
                if key < 11737771317860 then
                  1691
                else
                  1417
              else
                if key < 11756378700538 then
                  626
                else
                  583
            else
              if key < 11760441221288 then
                if key < 11759709848642 then
                  402
                else
                  900
              else
                if key < 11761029909095 then
                  1812
                else
                  687
          else
            if key < 11774264017070 then
              if key < 11773294776758 then
                if key < 11769919077115 then
                  470
                else
                  1589
              else
                if key < 11774201295838 then
                  1114
                else
                  2597
            else
              if key < 11781792788398 then
                if key < 11774440147010 then
                  1577
                else
                  2524
              else
                if key < 11782442170134 then
                  258
                else
                  2019
        else
          if key < 11850118798544 then
            if key < 11808431887923 then
              if key < 11806693698517 then
                if key < 11805961580764 then
                  1960
                else
                  2299
              else
                if key < 11808315989457 then
                  1695
                else
                  2198
            else
              if key < 11844893313457 then
                if key < 11842681553829 then
                  2130
                else
                  2506
              else
                if key < 11845616144328 then
                  964
                else
                  1186
          else
            if key < 11868055505834 then
              if key < 11857987705959 then
                if key < 11851662271679 then
                  2458
                else
                  2590
              else
                if key < 11866374174816 then
                  1418
                else
                  242
            else
              if key < 11873872409917 then
                if key < 11868745971309 then
                  2142
                else
                  1536
              else
                if key < 11874190364332 then
                  1097
                else
                  2238
  else
    if key < 12117373977614 then
      if key < 12033458290036 then
        if key < 11953216916507 then
          if key < 11936263857707 then
            if key < 11883958850664 then
              if key < 11880989422863 then
                if key < 11880141819413 then
                  1480
                else
                  723
              else
                if key < 11883272543970 then
                  166
                else
                  1946
            else
              if key < 11895074535654 then
                if key < 11888323662867 then
                  689
                else
                  1461
              else
                if key < 11935865981395 then
                  2583
                else
                  1751
          else
            if key < 11949837673815 then
              if key < 11946949875970 then
                if key < 11937046424446 then
                  1411
                else
                  1104
              else
                if key < 11948960182463 then
                  2675
                else
                  1288
            else
              if key < 11951371751457 then
                if key < 11949984977683 then
                  2352
                else
                  990
              else
                if key < 11951766938190 then
                  2194
                else
                  917
        else
          if key < 11982008961291 then
            if key < 11968526105738 then
              if key < 11966646711821 then
                if key < 11958550926960 then
                  997
                else
                  1592
              else
                if key < 11967642454917 then
                  1362
                else
                  124
            else
              if key < 11974598461761 then
                if key < 11970026126805 then
                  1746
                else
                  2226
              else
                if key < 11981637631615 then
                  2699
                else
                  1057
          else
            if key < 11989910459595 then
              if key < 11987705887828 then
                if key < 11987569971615 then
                  1244
                else
                  967
              else
                if key < 11987879244646 then
                  1235
                else
                  1227
            else
              if key < 11991436240769 then
                if key < 11991154520857 then
                  1860
                else
                  1518
              else
                if key < 12030729241834 then
                  493
                else
                  1573
      else
        if key < 12075942727055 then
          if key < 12063390319339 then
            if key < 12038411810597 then
              if key < 12034406611176 then
                if key < 12034049243303 then
                  411
                else
                  688
              else
                if key < 12038070651491 then
                  557
                else
                  2591
            else
              if key < 12063045563470 then
                if key < 12043570775428 then
                  1776
                else
                  1219
              else
                if key < 12063250088486 then
                  2682
                else
                  364
          else
            if key < 12071993311279 then
              if key < 12065663262723 then
                if key < 12063936628573 then
                  2599
                else
                  1944
              else
                if key < 12071976008339 then
                  2283
                else
                  2353
            else
              if key < 12073788630741 then
                if key < 12073098973327 then
                  410
                else
                  2022
              else
                if key < 12075141063211 then
                  2439
                else
                  2251
        else
          if key < 12117373915392 then
            if key < 12113562627241 then
              if key < 12100967607921 then
                if key < 12090794603796 then
                  1660
                else
                  2483
              else
                if key < 12112252139667 then
                  1042
                else
                  2031
            else
              if key < 12117373912013 then
                if key < 12116837229461 then
                  361
                else
                  2389
              else
                if key < 12117373915264 then
                  2778
                else
                  2776
          else
            if key < 12117373971660 then
              if key < 12117373954021 then
                if key < 12117373916357 then
                  2775
                else
                  2779
              else
                if key < 12117373969958 then
                  2772
                else
                  2774
            else
              if key < 12117373972451 then
                if key < 12117373972096 then
                  2782
                else
                  2780
              else
                if key < 12117373977571 then
                  2777
                else
                  2781
    else
      if key < 12258709623228 then
        if key < 12252004947085 then
          if key < 12136089127201 then
            if key < 12125044458259 then
              if key < 12120531137895 then
                if key < 12118301233011 then
                  2773
                else
                  1676
              else
                if key < 12121182072278 then
                  2434
                else
                  961
            else
              if key < 12126675123180 then
                if key < 12125922333636 then
                  753
                else
                  197
              else
                if key < 12135114087009 then
                  671
                else
                  431
          else
            if key < 12159650522771 then
              if key < 12152505424305 then
                if key < 12143631907988 then
                  1550
                else
                  1099
              else
                if key < 12158783852548 then
                  417
                else
                  1466
            else
              if key < 12172798384890 then
                if key < 12161997681065 then
                  1785
                else
                  1363
              else
                if key < 12251914810040 then
                  1879
                else
                  2112
        else
          if key < 12254417661786 then
            if key < 12254416268316 then
              if key < 12254416240992 then
                if key < 12254416159707 then
                  178
                else
                  2800
              else
                if key < 12254416244178 then
                  2798
                else
                  2797
            else
              if key < 12254417608338 then
                if key < 12254417209902 then
                  2801
                else
                  2794
              else
                if key < 12254417650889 then
                  2796
                else
                  2804
          else
            if key < 12254986893483 then
              if key < 12254417798673 then
                if key < 12254417670652 then
                  2802
                else
                  2799
              else
                if key < 12254417799740 then
                  2803
                else
                  2795
            else
              if key < 12257758116326 then
                if key < 12255454379852 then
                  787
                else
                  2685
              else
                if key < 12258651130710 then
                  450
                else
                  1873
      else
        if key < 12294997690990 then
          if key < 12270289314492 then
            if key < 12263254034735 then
              if key < 12262322602151 then
                if key < 12261546558797 then
                  2313
                else
                  457
              else
                if key < 12262652470904 then
                  907
                else
                  2094
            else
              if key < 12263834286616 then
                if key < 12263709896452 then
                  2626
                else
                  1360
              else
                if key < 12269422610116 then
                  458
                else
                  1309
          else
            if key < 12292832777852 then
              if key < 12278121361298 then
                if key < 12272232115482 then
                  1312
                else
                  475
              else
                if key < 12280003096164 then
                  1263
                else
                  279
            else
              if key < 12294997690855 then
                if key < 12294354613015 then
                  521
                else
                  1773
              else
                if key < 12294997690985 then
                  2756
                else
                  2754
        else
          if key < 12295765997934 then
            if key < 12294997693241 then
              if key < 12294997692535 then
                if key < 12294997691029 then
                  2753
                else
                  2757
              else
                if key < 12294997693173 then
                  2750
                else
                  2752
            else
              if key < 12294997693477 then
                if key < 12294997693273 then
                  2760
                else
                  2755
              else
                if key < 12294997693479 then
                  2759
                else
                  2751
          else
            if key < 12323865689290 then
              if key < 12308241103676 then
                if key < 12304301520820 then
                  324
                else
                  1433
              else
                if key < 12309968540429 then
                  2636
                else
                  2514
            else
              if key < 12330550513228 then
                if key < 12327337092397 then
                  1126
                else
                  650
              else
                if key < 12331089090433 then
                  1300
                else
                  991

private def bucket9 (key : Nat) : Nat :=
  if key < 12902377702426 then
    if key < 12727725516521 then
      if key < 12613739621290 then
        if key < 12538382075596 then
          if key < 12352711189288 then
            if key < 12348115896661 then
              if key < 12338449401445 then
                if key < 12335892228357 then
                  2676
                else
                  2420
              else
                if key < 12348087761179 then
                  106
                else
                  198
            else
              if key < 12349965201926 then
                if key < 12348248197238 then
                  645
                else
                  1318
              else
                if key < 12350995543207 then
                  429
                else
                  2388
          else
            if key < 12529488039477 then
              if key < 12521206607229 then
                if key < 12519308892702 then
                  1652
                else
                  294
              else
                if key < 12529379541647 then
                  1140
                else
                  796
            else
              if key < 12535507376210 then
                if key < 12530072934029 then
                  2199
                else
                  131
              else
                if key < 12537928639171 then
                  1182
                else
                  160
        else
          if key < 12562201086790 then
            if key < 12545579223980 then
              if key < 12544666826940 then
                if key < 12538599916308 then
                  1370
                else
                  1120
              else
                if key < 12545572037089 then
                  810
                else
                  1744
            else
              if key < 12548307545044 then
                if key < 12545993954923 then
                  172
                else
                  1814
              else
                if key < 12561684799452 then
                  886
                else
                  2414
          else
            if key < 12606400641616 then
              if key < 12568301516644 then
                if key < 12562332588404 then
                  1835
                else
                  743
              else
                if key < 12571451977386 then
                  523
                else
                  2697
            else
              if key < 12608797340295 then
                if key < 12606402552426 then
                  2564
                else
                  2491
              else
                if key < 12610686779573 then
                  2406
                else
                  2481
      else
        if key < 12675091455955 then
          if key < 12646940553263 then
            if key < 12632112465278 then
              if key < 12621709639709 then
                if key < 12616814323328 then
                  306
                else
                  2499
              else
                if key < 12630805126207 then
                  1310
                else
                  494
            else
              if key < 12636665716113 then
                if key < 12635605036052 then
                  2581
                else
                  670
              else
                if key < 12643646923507 then
                  1587
                else
                  2374
          else
            if key < 12651231709569 then
              if key < 12647329520211 then
                if key < 12647028188566 then
                  1821
                else
                  781
              else
                if key < 12648454806973 then
                  1012
                else
                  507
            else
              if key < 12654376039429 then
                if key < 12652973891526 then
                  2669
                else
                  254
              else
                if key < 12654557760711 then
                  2370
                else
                  882
        else
          if key < 12688407514447 then
            if key < 12685024756952 then
              if key < 12677745631394 then
                if key < 12675260601214 then
                  299
                else
                  926
              else
                if key < 12681998864573 then
                  448
                else
                  2216
            else
              if key < 12685373287078 then
                if key < 12685030649107 then
                  2330
                else
                  968
              else
                if key < 12686677430834 then
                  1570
                else
                  1496
          else
            if key < 12727725474513 then
              if key < 12691573755089 then
                if key < 12691521335586 then
                  535
                else
                  2009
              else
                if key < 12691878532891 then
                  339
                else
                  939
            else
              if key < 12727725477892 then
                if key < 12727725477764 then
                  2778
                else
                  2776
              else
                if key < 12727725478857 then
                  2775
                else
                  2779
    else
      if key < 12849795790264 then
        if key < 12745437146383 then
          if key < 12745433286040 then
            if key < 12727725540071 then
              if key < 12727725534596 then
                if key < 12727725534160 then
                  2772
                else
                  2782
              else
                if key < 12727725534951 then
                  2780
                else
                  2777
            else
              if key < 12728127990809 then
                if key < 12727725540114 then
                  2781
                else
                  2773
              else
                if key < 12735756617710 then
                  1019
                else
                  2620
          else
            if key < 12745437144154 then
              if key < 12745437144110 then
                if key < 12745437143980 then
                  134
                else
                  2756
              else
                if key < 12745437144115 then
                  2754
                else
                  2753
            else
              if key < 12745437146298 then
                if key < 12745437145660 then
                  2757
                else
                  2750
              else
                if key < 12745437146366 then
                  2752
                else
                  2760
        else
          if key < 12831753299705 then
            if key < 12752915327136 then
              if key < 12745437146602 then
                if key < 12745437146398 then
                  2758
                else
                  2755
              else
                if key < 12752776532319 then
                  2759
                else
                  2507
            else
              if key < 12807161831634 then
                if key < 12799336694285 then
                  319
                else
                  2623
              else
                if key < 12824127403569 then
                  1526
                else
                  1027
          else
            if key < 12838885397115 then
              if key < 12833779986172 then
                if key < 12833717666741 then
                  2137
                else
                  1383
              else
                if key < 12834734811786 then
                  894
                else
                  1749
            else
              if key < 12841081658808 then
                if key < 12840782771651 then
                  566
                else
                  1929
              else
                if key < 12846478833822 then
                  1937
                else
                  1486
      else
        if key < 12861483220516 then
          if key < 12849795852571 then
            if key < 12849795844958 then
              if key < 12849795791357 then
                if key < 12849795790392 then
                  2776
                else
                  2775
              else
                if key < 12849795829021 then
                  2779
                else
                  2772
            else
              if key < 12849795847096 then
                if key < 12849795846660 then
                  2774
                else
                  2782
              else
                if key < 12849795847451 then
                  2780
                else
                  2777
          else
            if key < 12853194899584 then
              if key < 12850248175223 then
                if key < 12849795852614 then
                  2781
                else
                  2773
              else
                if key < 12851329737732 then
                  325
                else
                  326
            else
              if key < 12853733809760 then
                if key < 12853260688483 then
                  1207
                else
                  1864
              else
                if key < 12861478252148 then
                  735
                else
                  1614
        else
          if key < 12881315577020 then
            if key < 12865274829934 then
              if key < 12862468972105 then
                if key < 12862083857223 then
                  2312
                else
                  2132
              else
                if key < 12864908462066 then
                  1672
                else
                  2253
            else
              if key < 12867161303667 then
                if key < 12866890384179 then
                  1388
                else
                  1492
              else
                if key < 12867293240445 then
                  2547
                else
                  2390
          else
            if key < 12888541388722 then
              if key < 12881944054089 then
                if key < 12881632235334 then
                  1146
                else
                  1594
              else
                if key < 12885279415994 then
                  2325
                else
                  2440
            else
              if key < 12898491559077 then
                if key < 12898179561619 then
                  1780
                else
                  2344
              else
                if key < 12899446848834 then
                  1770
                else
                  1438
  else
    if key < 13132247131727 then
      if key < 13054470534170 then
        if key < 13017356663027 then
          if key < 12925253451351 then
            if key < 12906947705880 then
              if key < 12903938528521 then
                if key < 12903116441963 then
                  2633
                else
                  1850
              else
                if key < 12906704340884 then
                  2318
                else
                  987
            else
              if key < 12911103967541 then
                if key < 12907186869236 then
                  2257
                else
                  1633
              else
                if key < 12913690106984 then
                  548
                else
                  1743
          else
            if key < 13017355612832 then
              if key < 12936064897617 then
                if key < 12926959579477 then
                  1431
                else
                  2465
              else
                if key < 12936551545067 then
                  2295
                else
                  1880
            else
              if key < 13017355697303 then
                if key < 13017355694117 then
                  2800
                else
                  2798
              else
                if key < 13017355721441 then
                  2797
                else
                  2801
        else
          if key < 13027418520232 then
            if key < 13017357251798 then
              if key < 13017357114911 then
                if key < 13017357104014 then
                  2794
                else
                  2804
              else
                if key < 13017357123777 then
                  2802
                else
                  2799
            else
              if key < 13017841350552 then
                if key < 13017357252865 then
                  2803
                else
                  2795
              else
                if key < 13021139397579 then
                  530
                else
                  2213
          else
            if key < 13039774641353 then
              if key < 13037827429347 then
                if key < 13028738409634 then
                  1041
                else
                  1180
              else
                if key < 13037887742851 then
                  169
                else
                  1297
            else
              if key < 13042561646739 then
                if key < 13041158775332 then
                  473
                else
                  2315
              else
                if key < 13051062671176 then
                  1499
                else
                  1138
      else
        if key < 13094195069135 then
          if key < 13072696965298 then
            if key < 13059254164742 then
              if key < 13054854384963 then
                if key < 13054713799101 then
                  729
                else
                  835
              else
                if key < 13057488392270 then
                  1220
                else
                  245
            else
              if key < 13066571831630 then
                if key < 13063872873667 then
                  1189
                else
                  1384
              else
                if key < 13070279502455 then
                  2218
                else
                  1087
          else
            if key < 13088766451059 then
              if key < 13076101826309 then
                if key < 13075911509786 then
                  1896
                else
                  2532
              else
                if key < 13086335131008 then
                  1025
                else
                  416
            else
              if key < 13093489880538 then
                if key < 13090299539613 then
                  146
                else
                  1284
              else
                if key < 13094124270553 then
                  2049
                else
                  880
        else
          if key < 13100661755741 then
            if key < 13100661753490 then
              if key < 13100661753355 then
                if key < 13094949422614 then
                  949
                else
                  1657
              else
                if key < 13100661753485 then
                  2756
                else
                  2754
            else
              if key < 13100661755035 then
                if key < 13100661753529 then
                  2753
                else
                  2757
              else
                if key < 13100661755673 then
                  2750
                else
                  2752
          else
            if key < 13102389391595 then
              if key < 13100661755977 then
                if key < 13100661755758 then
                  2760
                else
                  2758
              else
                if key < 13100661755979 then
                  2759
                else
                  2751
            else
              if key < 13110086272242 then
                if key < 13103182673210 then
                  2679
                else
                  354
              else
                if key < 13110857721579 then
                  1358
                else
                  1768
    else
      if key < 13262666622171 then
        if key < 13225496939673 then
          if key < 13188939116130 then
            if key < 13150198619915 then
              if key < 13143050052680 then
                if key < 13141390464273 then
                  1061
                else
                  1545
              else
                if key < 13148358248258 then
                  1482
                else
                  2248
            else
              if key < 13151272883319 then
                if key < 13150895424611 then
                  2247
                else
                  1818
              else
                if key < 13185502595027 then
                  2427
                else
                  1188
          else
            if key < 13210536208485 then
              if key < 13205393928320 then
                if key < 13189420846209 then
                  1917
                else
                  390
              else
                if key < 13208416450145 then
                  1078
                else
                  249
            else
              if key < 13218172729255 then
                if key < 13218134192757 then
                  985
                else
                  2642
              else
                if key < 13218459153522 then
                  884
                else
                  934
        else
          if key < 13249431915858 then
            if key < 13242600832742 then
              if key < 13227091168403 then
                if key < 13227032627067 then
                  2357
                else
                  1156
              else
                if key < 13231731495511 then
                  2185
                else
                  1106
            else
              if key < 13246363602735 then
                if key < 13242908412166 then
                  2565
                else
                  1648
              else
                if key < 13249278835490 then
                  311
                else
                  1390
          else
            if key < 13262666622152 then
              if key < 13261795570829 then
                if key < 13254007181046 then
                  489
                else
                  2147
              else
                if key < 13262666622151 then
                  185
                else
                  2721
            else
              if key < 13262666622165 then
                if key < 13262666622153 then
                  2721
                else
                  2721
              else
                if key < 13262666622170 then
                  2721
                else
                  2721
      else
        if key < 13438645868517 then
          if key < 13265188579604 then
            if key < 13265188579514 then
              if key < 13264700373173 then
                if key < 13262666622172 then
                  2721
                else
                  2721
              else
                if key < 13264935340386 then
                  766
                else
                  1965
            else
              if key < 13265188579576 then
                if key < 13265188579516 then
                  2734
                else
                  2734
              else
                if key < 13265188579601 then
                  2734
                else
                  2734
          else
            if key < 13266390398042 then
              if key < 13265188579614 then
                if key < 13265188579605 then
                  2734
                else
                  2734
              else
                if key < 13266388304154 then
                  2734
                else
                  2511
            else
              if key < 13437973971729 then
                if key < 13437104800334 then
                  1058
                else
                  1704
              else
                if key < 13438209592641 then
                  1376
                else
                  2482
        else
          if key < 13460147349513 then
            if key < 13447929110423 then
              if key < 13444290211363 then
                if key < 13439115384932 then
                  1079
                else
                  610
              else
                if key < 13447405342380 then
                  1396
                else
                  1729
            else
              if key < 13455414268213 then
                if key < 13449567121508 then
                  1266
                else
                  1838
              else
                if key < 13460050901008 then
                  1528
                else
                  156
          else
            if key < 13460147391521 then
              if key < 13460147352892 then
                if key < 13460147352764 then
                  2778
                else
                  2776
              else
                if key < 13460147353857 then
                  2775
                else
                  2779
            else
              if key < 13460147409160 then
                if key < 13460147407458 then
                  2772
                else
                  2774
              else
                if key < 13460147409596 then
                  2782
                else
                  2780

private def bucket10 (key : Nat) : Nat :=
  if key < 14734162329026 then
    if key < 13646612720220 then
      if key < 13589799549755 then
        if key < 13486238876760 then
          if key < 13479079722279 then
            if key < 13477371929089 then
              if key < 13461170826971 then
                if key < 13460147415071 then
                  2777
                else
                  2781
              else
                if key < 13463969311202 then
                  257
                else
                  407
            else
              if key < 13479079722235 then
                if key < 13479079722105 then
                  946
                else
                  2756
              else
                if key < 13479079722240 then
                  2754
                else
                  2753
          else
            if key < 13479079724523 then
              if key < 13479079724491 then
                if key < 13479079723785 then
                  2757
                else
                  2750
              else
                if key < 13479079724508 then
                  2760
                else
                  2758
            else
              if key < 13479079724729 then
                if key < 13479079724727 then
                  2755
                else
                  2759
              else
                if key < 13483829856477 then
                  2751
                else
                  1464
        else
          if key < 13586954368507 then
            if key < 13558609037910 then
              if key < 13556358662694 then
                if key < 13553567794651 then
                  965
                else
                  845
              else
                if key < 13556912739903 then
                  2672
                else
                  1192
            else
              if key < 13561428787067 then
                if key < 13559517258988 then
                  955
                else
                  705
              else
                if key < 13563444956648 then
                  2026
                else
                  252
          else
            if key < 13589799269288 then
              if key < 13589799263823 then
                if key < 13589799247566 then
                  989
                else
                  2789
              else
                if key < 13589799264460 then
                  2787
                else
                  2786
            else
              if key < 13589799545802 then
                if key < 13589799537292 then
                  2790
                else
                  2785
              else
                if key < 13589799547982 then
                  2793
                else
                  2791
      else
        if key < 13631761606672 then
          if key < 13594686194286 then
            if key < 13590352273830 then
              if key < 13589799575573 then
                if key < 13589799575359 then
                  2788
                else
                  2792
              else
                if key < 13590015979302 then
                  2784
                else
                  1451
            else
              if key < 13592799001360 then
                if key < 13591090988820 then
                  1257
                else
                  2067
              else
                if key < 13592914193473 then
                  1920
                else
                  2501
          else
            if key < 13608868708959 then
              if key < 13599623690135 then
                if key < 13597990067648 then
                  1249
                else
                  1498
              else
                if key < 13600932370548 then
                  2555
                else
                  1102
            else
              if key < 13625111450291 then
                if key < 13609504223838 then
                  1688
                else
                  903
              else
                if key < 13631373792016 then
                  1122
                else
                  1339
        else
          if key < 13643252878346 then
            if key < 13643252822607 then
              if key < 13643252818263 then
                if key < 13639199682414 then
                  981
                else
                  1245
              else
                if key < 13643252821514 then
                  2778
                else
                  2776
            else
              if key < 13643252876208 then
                if key < 13643252860271 then
                  2779
                else
                  2772
              else
                if key < 13643252877910 then
                  2774
                else
                  2782
          else
            if key < 13643600022980 then
              if key < 13643252883821 then
                if key < 13643252878701 then
                  2780
                else
                  2777
              else
                if key < 13643252883864 then
                  2781
                else
                  2773
            else
              if key < 13644944899852 then
                if key < 13643632057980 then
                  2013
                else
                  2529
              else
                if key < 13645466568005 then
                  1571
                else
                  1882
    else
      if key < 14568160243244 then
        if key < 14545986903663 then
          if key < 13683611097365 then
            if key < 13675266709671 then
              if key < 13661568801819 then
                if key < 13647101928410 then
                  1139
                else
                  341
              else
                if key < 13661761864326 then
                  2537
                else
                  2463
            else
              if key < 13679107192798 then
                if key < 13676568099559 then
                  2109
                else
                  1540
              else
                if key < 13680558169940 then
                  612
                else
                  2166
          else
            if key < 13697095872141 then
              if key < 13687826057398 then
                if key < 13683737942260 then
                  515
                else
                  2432
              else
                if key < 13696942317079 then
                  1343
                else
                  1703
            else
              if key < 14531365004858 then
                if key < 14531028876352 then
                  2498
                else
                  1445
              else
                if key < 14545553485485 then
                  2036
                else
                  449
        else
          if key < 14563766041597 then
            if key < 14562715600573 then
              if key < 14553302291541 then
                if key < 14550367630828 then
                  863
                else
                  2415
              else
                if key < 14558294554139 then
                  600
                else
                  558
            else
              if key < 14563692553402 then
                if key < 14563438538026 then
                  1226
                else
                  39
              else
                if key < 14563702512164 then
                  37
                else
                  36
          else
            if key < 14567777663704 then
              if key < 14566720397904 then
                if key < 14563777942011 then
                  351
                else
                  40
              else
                if key < 14567115698709 then
                  33
                else
                  2289
            else
              if key < 14568098483236 then
                if key < 14567965510036 then
                  1500
                else
                  35
              else
                if key < 14568132536921 then
                  43
                else
                  41
      else
        if key < 14659696064577 then
          if key < 14597271574426 then
            if key < 14578773658696 then
              if key < 14568563642414 then
                if key < 14568560307739 then
                  38
                else
                  42
              else
                if key < 14577506431846 then
                  34
                else
                  1736
            else
              if key < 14589927288164 then
                if key < 14583599777926 then
                  2122
                else
                  1015
              else
                if key < 14596700814507 then
                  867
                else
                  2531
          else
            if key < 14628035719764 then
              if key < 14614129051661 then
                if key < 14604304911294 then
                  415
                else
                  1159
              else
                if key < 14624974469889 then
                  1579
                else
                  1973
            else
              if key < 14633987412846 then
                if key < 14631121320684 then
                  1315
                else
                  1541
              else
                if key < 14638324586398 then
                  1889
                else
                  275
        else
          if key < 14670317926735 then
            if key < 14665421747210 then
              if key < 14660117819911 then
                if key < 14659698989227 then
                  2062
                else
                  2694
              else
                if key < 14661655883636 then
                  2178
                else
                  2695
            else
              if key < 14669636346136 then
                if key < 14665936123977 then
                  773
                else
                  1595
              else
                if key < 14670015482202 then
                  1346
                else
                  921
          else
            if key < 14716036553354 then
              if key < 14714865458670 then
                if key < 14673550919461 then
                  2065
                else
                  1214
              else
                if key < 14715958369646 then
                  640
                else
                  977
            else
              if key < 14729196395597 then
                if key < 14720549952051 then
                  1903
                else
                  140
              else
                if key < 14730512974041 then
                  606
                else
                  2203
  else
    if key < 14905328492567 then
      if key < 14815511549707 then
        if key < 14807636107132 then
          if key < 14765350532413 then
            if key < 14748936160707 then
              if key < 14742691842307 then
                if key < 14738663896589 then
                  433
                else
                  727
              else
                if key < 14745022291786 then
                  225
                else
                  1989
            else
              if key < 14756016742739 then
                if key < 14754432955326 then
                  710
                else
                  456
              else
                if key < 14757870357542 then
                  1696
                else
                  579
          else
            if key < 14783004542453 then
              if key < 14772296038163 then
                if key < 14768152526191 then
                  1546
                else
                  2201
              else
                if key < 14772786301917 then
                  635
                else
                  794
            else
              if key < 14786452098551 then
                if key < 14784930285761 then
                  1397
                else
                  1612
              else
                if key < 14794378189410 then
                  2048
                else
                  1912
        else
          if key < 14810502672982 then
            if key < 14810502394288 then
              if key < 14810502372566 then
                if key < 14808086591369 then
                  2645
                else
                  614
              else
                if key < 14810502389460 then
                  2789
                else
                  2786
            else
              if key < 14810502662292 then
                if key < 14810502582605 then
                  2790
                else
                  2783
              else
                if key < 14810502670802 then
                  2785
                else
                  2793
          else
            if key < 14810515474261 then
              if key < 14810502700359 then
                if key < 14810502674755 then
                  2791
                else
                  2788
              else
                if key < 14810502700573 then
                  2792
                else
                  2784
            else
              if key < 14812769791922 then
                if key < 14811778943051 then
                  2135
                else
                  1981
              else
                if key < 14812850764271 then
                  898
                else
                  1292
      else
        if key < 14847927508415 then
          if key < 14835403143330 then
            if key < 14824761869726 then
              if key < 14817581570991 then
                if key < 14817462328804 then
                  2230
                else
                  879
              else
                if key < 14817926923611 then
                  2012
                else
                  2010
            else
              if key < 14835260639701 then
                if key < 14833817158795 then
                  527
                else
                  2151
              else
                if key < 14835299438179 then
                  2328
                else
                  571
          else
            if key < 14835420528420 then
              if key < 14835420528402 then
                if key < 14835420528401 then
                  2627
                else
                  2724
              else
                if key < 14835420528415 then
                  2724
                else
                  2724
            else
              if key < 14835420528422 then
                if key < 14835420528421 then
                  2724
                else
                  2724
              else
                if key < 14836856338080 then
                  2724
                else
                  274
        else
          if key < 14853228677221 then
            if key < 14849402953830 then
              if key < 14848490963695 then
                if key < 14848099732541 then
                  780
                else
                  2446
              else
                if key < 14849285576926 then
                  2175
                else
                  248
            else
              if key < 14849471365421 then
                if key < 14849468491757 then
                  345
                else
                  179
              else
                if key < 14852129993364 then
                  2613
                else
                  1448
          else
            if key < 14859881080040 then
              if key < 14857090563401 then
                if key < 14856341344902 then
                  801
                else
                  1952
              else
                if key < 14858000343059 then
                  2549
                else
                  1798
            else
              if key < 14898302594807 then
                if key < 14896091570976 then
                  2039
                else
                  1913
              else
                if key < 14899674103348 then
                  1752
                else
                  958
    else
      if key < 15043727302058 then
        if key < 14964378273898 then
          if key < 14928799877544 then
            if key < 14925912372354 then
              if key < 14906879242589 then
                if key < 14905461154898 then
                  1264
                else
                  696
              else
                if key < 14918985568959 then
                  1073
                else
                  1956
            else
              if key < 14928326050385 then
                if key < 14926629738820 then
                  1808
                else
                  664
              else
                if key < 14928680747472 then
                  1424
                else
                  782
          else
            if key < 14934724833792 then
              if key < 14932659458928 then
                if key < 14930213920904 then
                  828
                else
                  1664
              else
                if key < 14933565601117 then
                  1250
                else
                  1516
            else
              if key < 14946376291334 then
                if key < 14934799148070 then
                  2276
                else
                  1569
              else
                if key < 14963829991694 then
                  2371
                else
                  680
        else
          if key < 15003250599653 then
            if key < 14986974463826 then
              if key < 14968186884891 then
                if key < 14966820170057 then
                  2234
                else
                  1555
              else
                if key < 14974833547845 then
                  2108
                else
                  2677
            else
              if key < 14998581670040 then
                if key < 14988179253522 then
                  1241
                else
                  2614
              else
                if key < 15000277080557 then
                  501
                else
                  2459
          else
            if key < 15016999145760 then
              if key < 15005279874083 then
                if key < 15003264540858 then
                  2308
                else
                  1548
              else
                if key < 15009405025259 then
                  2598
                else
                  544
            else
              if key < 15038230299734 then
                if key < 15024930914457 then
                  1158
                else
                  1134
              else
                if key < 15041104561055 then
                  683
                else
                  1317
      else
        if key < 15478982251809 then
          if key < 15436366039919 then
            if key < 15431045485569 then
              if key < 15424750600347 then
                if key < 15424591634572 then
                  1681
                else
                  1011
              else
                if key < 15427403839230 then
                  703
                else
                  1049
            else
              if key < 15434685397386 then
                if key < 15431614480816 then
                  477
                else
                  463
              else
                if key < 15435258412920 then
                  1456
                else
                  1764
          else
            if key < 15439907903570 then
              if key < 15436575901019 then
                if key < 15436545758672 then
                  2047
                else
                  1894
              else
                if key < 15439897176680 then
                  392
                else
                  2082
            else
              if key < 15475626123196 then
                if key < 15473844164886 then
                  1333
                else
                  2704
              else
                if key < 15478957290290 then
                  344
                else
                  386
        else
          if key < 15495720854191 then
            if key < 15495713611035 then
              if key < 15482463061610 then
                if key < 15482317270382 then
                  565
                else
                  668
              else
                if key < 15483608766617 then
                  2621
                else
                  951
            else
              if key < 15495714033394 then
                if key < 15495714017460 then
                  2811
                else
                  2809
              else
                if key < 15495714154082 then
                  2808
                else
                  2812
          else
            if key < 15495721805867 then
              if key < 15495721121434 then
                if key < 15495721066948 then
                  2807
                else
                  2815
              else
                if key < 15495721165764 then
                  2813
                else
                  2810
            else
              if key < 15496120792452 then
                if key < 15495721811202 then
                  2814
                else
                  2806
              else
                if key < 15498854154335 then
                  1966
                else
                  240

private def bucket11 (key : Nat) : Nat :=
  if key < 15972450145855 then
    if key < 15697870239291 then
      if key < 15598430725683 then
        if key < 15542795104110 then
          if key < 15519195928557 then
            if key < 15509475533942 then
              if key < 15507230054177 then
                if key < 15501131904440 then
                  1996
                else
                  1473
              else
                if key < 15507308443051 then
                  1024
                else
                  460
            else
              if key < 15514187591026 then
                if key < 15509539267640 then
                  874
                else
                  1279
              else
                if key < 15517122334959 then
                  293
                else
                  851
          else
            if key < 15531379169769 then
              if key < 15528007142394 then
                if key < 15520671048039 then
                  913
                else
                  2430
              else
                if key < 15528045751348 then
                  2089
                else
                  982
            else
              if key < 15536993115760 then
                if key < 15536639226183 then
                  2426
                else
                  2497
              else
                if key < 15539286646207 then
                  1607
                else
                  2305
        else
          if key < 15573587258703 then
            if key < 15553839958882 then
              if key < 15543600239733 then
                if key < 15543063050511 then
                  1678
                else
                  195
              else
                if key < 15546052473330 then
                  827
                else
                  611
            else
              if key < 15570707455884 then
                if key < 15557335607898 then
                  90
                else
                  1620
              else
                if key < 15571013786321 then
                  1942
                else
                  569
          else
            if key < 15596733705758 then
              if key < 15583573570757 then
                if key < 15575603974019 then
                  2523
                else
                  1130
              else
                if key < 15593119018494 then
                  2641
                else
                  1237
            else
              if key < 15598053576448 then
                if key < 15598003782639 then
                  50
                else
                  48
              else
                if key < 15598371223610 then
                  47
                else
                  362
      else
        if key < 15622342554320 then
          if key < 15618051242633 then
            if key < 15614113498051 then
              if key < 15610872716153 then
                if key < 15599153548778 then
                  51
                else
                  360
              else
                if key < 15613143005148 then
                  1841
                else
                  44
            else
              if key < 15615348275915 then
                if key < 15615119509173 then
                  1265
                else
                  2300
              else
                if key < 15617887279026 then
                  2271
                else
                  1271
          else
            if key < 15620033431808 then
              if key < 15618429334147 then
                if key < 15618179246633 then
                  2159
                else
                  2091
              else
                if key < 15619368565809 then
                  1511
                else
                  46
            else
              if key < 15620342231846 then
                if key < 15620203700232 then
                  54
                else
                  52
              else
                if key < 15622339936172 then
                  49
                else
                  1690
        else
          if key < 15668718404303 then
            if key < 15657784132355 then
              if key < 15622774340769 then
                if key < 15622359227697 then
                  53
                else
                  45
              else
                if key < 15656961672859 then
                  1621
                else
                  1756
            else
              if key < 15667073174859 then
                if key < 15659454954611 then
                  2530
                else
                  1378
              else
                if key < 15667160418540 then
                  1747
                else
                  1405
          else
            if key < 15695887163644 then
              if key < 15689776737016 then
                if key < 15673409309109 then
                  916
                else
                  2133
              else
                if key < 15692589044651 then
                  2138
                else
                  1771
            else
              if key < 15697537860114 then
                if key < 15697105286610 then
                  1258
                else
                  2375
              else
                if key < 15697539905259 then
                  432
                else
                  1026
    else
      if key < 15802381044419 then
        if key < 15763461635433 then
          if key < 15732855553367 then
            if key < 15725179411309 then
              if key < 15700543524417 then
                if key < 15700484113096 then
                  119
                else
                  1520
              else
                if key < 15702020329483 then
                  697
                else
                  1640
            else
              if key < 15729177456445 then
                if key < 15726486658360 then
                  2044
                else
                  2171
              else
                if key < 15730503467257 then
                  878
                else
                  1938
          else
            if key < 15744193625980 then
              if key < 15742420846651 then
                if key < 15741324675273 then
                  2568
                else
                  2577
              else
                if key < 15743856067427 then
                  2461
                else
                  649
            else
              if key < 15749342433964 then
                if key < 15744534338819 then
                  409
                else
                  1077
              else
                if key < 15763045088164 then
                  436
                else
                  2542
        else
          if key < 15796353677897 then
            if key < 15781600242598 then
              if key < 15774041685580 then
                if key < 15765898887755 then
                  2477
                else
                  426
              else
                if key < 15776231658404 then
                  1124
                else
                  2273
            else
              if key < 15789444594666 then
                if key < 15782528657721 then
                  1065
                else
                  2027
              else
                if key < 15796273254513 then
                  2489
                else
                  1682
          else
            if key < 15802381033078 then
              if key < 15802381032402 then
                if key < 15801065572096 then
                  588
                else
                  1170
              else
                if key < 15802381033052 then
                  2767
                else
                  2765
            else
              if key < 15802381043991 then
                if key < 15802381033271 then
                  2764
                else
                  2768
              else
                if key < 15802381044332 then
                  2763
                else
                  2771
      else
        if key < 15915912283395 then
          if key < 15850186273930 then
            if key < 15802708665205 then
              if key < 15802381045514 then
                if key < 15802381044490 then
                  2769
                else
                  2766
              else
                if key < 15802381045522 then
                  2770
                else
                  2762
            else
              if key < 15843788041295 then
                if key < 15840030217554 then
                  1476
                else
                  1423
              else
                if key < 15844148559013 then
                  1951
                else
                  1867
          else
            if key < 15859165263510 then
              if key < 15854721166292 then
                if key < 15851260220222 then
                  1590
                else
                  1959
              else
                if key < 15856178055851 then
                  1730
                else
                  2254
            else
              if key < 15912582470084 then
                if key < 15904413365070 then
                  522
                else
                  1984
              else
                if key < 15912819183888 then
                  1457
                else
                  630
        else
          if key < 15956601120391 then
            if key < 15935147619047 then
              if key < 15919280138959 then
                if key < 15916067553457 then
                  726
                else
                  1006
              else
                if key < 15919719614445 then
                  1316
                else
                  1326
            else
              if key < 15950349856994 then
                if key < 15949478079855 then
                  1552
                else
                  1900
              else
                if key < 15953449360295 then
                  2362
                else
                  819
          else
            if key < 15967246657277 then
              if key < 15958391760365 then
                if key < 15956919605955 then
                  1586
                else
                  815
              else
                if key < 15967155943480 then
                  111
                else
                  2079
            else
              if key < 15971163947617 then
                if key < 15969381208472 then
                  2593
                else
                  98
              else
                if key < 15971810864889 then
                  286
                else
                  861
  else
    if key < 16336381295073 then
      if key < 16088519652559 then
        if key < 16069114936277 then
          if key < 16068509154265 then
            if key < 15987263429259 then
              if key < 15986189595565 then
                if key < 15985567043332 then
                  1710
                else
                  567
              else
                if key < 15987082159738 then
                  1508
                else
                  192
            else
              if key < 15988711635330 then
                if key < 15988338017826 then
                  1513
                else
                  925
              else
                if key < 16065754131444 then
                  2338
                else
                  2670
          else
            if key < 16069114475527 then
              if key < 16069113509803 then
                if key < 16069113506617 then
                  244
                else
                  2798
              else
                if key < 16069113533941 then
                  2797
                else
                  2801
            else
              if key < 16069114916514 then
                if key < 16069114873963 then
                  2794
                else
                  2796
              else
                if key < 16069114927411 then
                  2804
                else
                  2802
        else
          if key < 16078035961761 then
            if key < 16075798973673 then
              if key < 16069115065365 then
                if key < 16069115064298 then
                  2799
                else
                  2803
              else
                if key < 16071135632279 then
                  2795
                else
                  2255
            else
              if key < 16078021338514 then
                if key < 16076004950673 then
                  96
                else
                  204
              else
                if key < 16078025112735 then
                  2073
                else
                  1804
          else
            if key < 16087820433805 then
              if key < 16080423130582 then
                if key < 16080130115180 then
                  2705
                else
                  2189
              else
                if key < 16081368913196 then
                  347
                else
                  585
            else
              if key < 16088519652555 then
                if key < 16087820433809 then
                  2706
                else
                  2706
              else
                if key < 16088519652558 then
                  2709
                else
                  2709
      else
        if key < 16118667507404 then
          if key < 16111886866072 then
            if key < 16107462193316 then
              if key < 16102824357697 then
                if key < 16092818575583 then
                  2709
                else
                  143
              else
                if key < 16106649751679 then
                  116
                else
                  784
            else
              if key < 16109221635514 then
                if key < 16107622294636 then
                  348
                else
                  2453
              else
                if key < 16109527977558 then
                  1606
                else
                  2117
          else
            if key < 16118667506955 then
              if key < 16118667506947 then
                if key < 16118667506921 then
                  1848
                else
                  2749
              else
                if key < 16118667506948 then
                  2749
                else
                  2749
            else
              if key < 16118667507384 then
                if key < 16118667507257 then
                  2749
                else
                  2749
              else
                if key < 16118667507401 then
                  2749
                else
                  2749
        else
          if key < 16148150184946 then
            if key < 16129618426639 then
              if key < 16124784068057 then
                if key < 16118667507445 then
                  2749
                else
                  2749
              else
                if key < 16127722746308 then
                  2292
                else
                  1357
            else
              if key < 16140607564265 then
                if key < 16131130649302 then
                  932
                else
                  2076
              else
                if key < 16147295612934 then
                  2006
                else
                  1225
          else
            if key < 16162381232261 then
              if key < 16154091239602 then
                if key < 16148566284955 then
                  1443
                else
                  1697
              else
                if key < 16155735962096 then
                  1229
                else
                  1886
            else
              if key < 16167570173026 then
                if key < 16167563994008 then
                  93
                else
                  757
              else
                if key < 16336381278816 then
                  2505
                else
                  2789
    else
      if key < 16428411556990 then
        if key < 16359332863858 then
          if key < 16336381606823 then
            if key < 16336381568542 then
              if key < 16336381300538 then
                if key < 16336381295710 then
                  2787
                else
                  2786
              else
                if key < 16336381488855 then
                  2790
                else
                  2783
            else
              if key < 16336381579232 then
                if key < 16336381577052 then
                  2785
                else
                  2793
              else
                if key < 16336381606609 then
                  2791
                else
                  2792
          else
            if key < 16350667704864 then
              if key < 16344835189614 then
                if key < 16341423522392 then
                  2784
                else
                  2596
              else
                if key < 16346981588947 then
                  1479
                else
                  842
            else
              if key < 16353868308976 then
                if key < 16350753034722 then
                  1404
                else
                  652
              else
                if key < 16359280161105 then
                  651
                else
                  756
        else
          if key < 16382290775880 then
            if key < 16361175053702 then
              if key < 16359723782398 then
                if key < 16359402716728 then
                  988
                else
                  1414
              else
                if key < 16360265321295 then
                  1914
                else
                  2343
            else
              if key < 16376315180583 then
                if key < 16361299262913 then
                  1636
                else
                  2334
              else
                if key < 16378518679152 then
                  2154
                else
                  1144
          else
            if key < 16425522993614 then
              if key < 16421895276154 then
                if key < 16385943052639 then
                  151
                else
                  1694
              else
                if key < 16422807330832 then
                  1064
                else
                  1194
            else
              if key < 16427268930666 then
                if key < 16427268873171 then
                  617
                else
                  1711
              else
                if key < 16428080522383 then
                  139
                else
                  748
      else
        if key < 16490289986755 then
          if key < 16450352660759 then
            if key < 16431962273928 then
              if key < 16430129228410 then
                if key < 16429986532202 then
                  502
                else
                  2407
              else
                if key < 16431073412055 then
                  1817
                else
                  2180
            else
              if key < 16446365572546 then
                if key < 16432105885834 then
                  1028
                else
                  2214
              else
                if key < 16446930301672 then
                  1217
                else
                  2275
          else
            if key < 16460762173269 then
              if key < 16456089498354 then
                if key < 16454258537986 then
                  444
                else
                  1283
              else
                if key < 16460733139948 then
                  1410
                else
                  2217
            else
              if key < 16467702818265 then
                if key < 16465230592270 then
                  228
                else
                  199
              else
                if key < 16472860498570 then
                  2595
                else
                  738
        else
          if key < 16506549761140 then
            if key < 16496478354477 then
              if key < 16493000227160 then
                if key < 16492169711988 then
                  1291
                else
                  665
              else
                if key < 16495553161398 then
                  236
                else
                  1164
            else
              if key < 16503251341684 then
                if key < 16500469559854 then
                  1514
                else
                  1724
              else
                if key < 16504652474558 then
                  2569
                else
                  2000
          else
            if key < 16511905166357 then
              if key < 16511905165264 then
                if key < 16511905162013 then
                  2412
                else
                  2778
              else
                if key < 16511905165392 then
                  2776
                else
                  2775
            else
              if key < 16511905219958 then
                if key < 16511905204021 then
                  2779
                else
                  2772
              else
                if key < 16511905221660 then
                  2774
                else
                  2782

private def bucket12 (key : Nat) : Nat :=
  if key < 17021995834104 then
    if key < 16832052878457 then
      if key < 16641021206440 then
        if key < 16551583059734 then
          if key < 16527910826053 then
            if key < 16515836963196 then
              if key < 16511905227614 then
                if key < 16511905222451 then
                  2780
                else
                  2777
              else
                if key < 16512276911483 then
                  2773
                else
                  1338
            else
              if key < 16524221819161 then
                if key < 16523263798648 then
                  1630
                else
                  1348
              else
                if key < 16526278100476 then
                  721
                else
                  284
          else
            if key < 16537886056765 then
              if key < 16535858943164 then
                if key < 16535077222294 then
                  860
                else
                  1361
              else
                if key < 16536227274509 then
                  1842
                else
                  1650
            else
              if key < 16545340497209 then
                if key < 16544772588677 then
                  2296
                else
                  1003
              else
                if key < 16550149963964 then
                  1262
                else
                  963
        else
          if key < 16567296502921 then
            if key < 16552336058809 then
              if key < 16552336058805 then
                if key < 16551705792259 then
                  289
                else
                  467
              else
                if key < 16552336058808 then
                  2712
                else
                  2712
            else
              if key < 16559711200485 then
                if key < 16559624729320 then
                  2712
                else
                  1707
              else
                if key < 16565440475679 then
                  1816
                else
                  1898
          else
            if key < 16606293677691 then
              if key < 16568892803336 then
                if key < 16567526311619 then
                  1223
                else
                  1549
              else
                if key < 16604279157288 then
                  590
                else
                  329
            else
              if key < 16612639967701 then
                if key < 16608116358208 then
                  1557
                else
                  2040
              else
                if key < 16620303646580 then
                  772
                else
                  2212
      else
        if key < 16727691052136 then
          if key < 16704008569803 then
            if key < 16694563727894 then
              if key < 16643472525214 then
                if key < 16642555357546 then
                  646
                else
                  2408
              else
                if key < 16651496260664 then
                  805
                else
                  387
            else
              if key < 16696627045521 then
                if key < 16695038467704 then
                  1408
                else
                  1855
              else
                if key < 16696882688703 then
                  465
                else
                  1059
          else
            if key < 16712430395988 then
              if key < 16704269159170 then
                if key < 16704192444433 then
                  2053
                else
                  1623
              else
                if key < 16711801508383 then
                  1972
                else
                  2059
            else
              if key < 16721719680690 then
                if key < 16714890441133 then
                  2309
                else
                  859
              else
                if key < 16725076506738 then
                  1602
                else
                  531
        else
          if key < 16750930808884 then
            if key < 16736770759173 then
              if key < 16730724482230 then
                if key < 16728605384226 then
                  2161
                else
                  2250
              else
                if key < 16732234549266 then
                  1267
                else
                  261
            else
              if key < 16738199560848 then
                if key < 16738174442691 then
                  383
                else
                  152
              else
                if key < 16750620730692 then
                  1932
                else
                  1979
          else
            if key < 16818635814669 then
              if key < 16817721551288 then
                if key < 16751431962676 then
                  1919
                else
                  1923
              else
                if key < 16817838917428 then
                  2656
                else
                  1739
            else
              if key < 16820880306730 then
                if key < 16819973972472 then
                  2411
                else
                  625
              else
                if key < 16831399364239 then
                  1430
                else
                  1085
    else
      if key < 16869175633682 then
        if key < 16838435730882 then
          if key < 16832054389402 then
            if key < 16832053928652 then
              if key < 16832052962928 then
                if key < 16832052959742 then
                  2800
                else
                  2798
              else
                if key < 16832052987066 then
                  2797
                else
                  2801
            else
              if key < 16832054369639 then
                if key < 16832054327088 then
                  2794
                else
                  2796
              else
                if key < 16832054380536 then
                  2804
                else
                  2802
          else
            if key < 16832748801984 then
              if key < 16832054518490 then
                if key < 16832054517423 then
                  2799
                else
                  2803
              else
                if key < 16832118386933 then
                  2795
                else
                  2146
            else
              if key < 16835829351198 then
                if key < 16834440025664 then
                  1877
                else
                  644
              else
                if key < 16836409067472 then
                  2589
                else
                  722
        else
          if key < 16852507563666 then
            if key < 16841690251636 then
              if key < 16840732996384 then
                if key < 16839036553663 then
                  1992
                else
                  1029
              else
                if key < 16841533871384 then
                  2035
                else
                  2551
            else
              if key < 16843794836982 then
                if key < 16843389975235 then
                  1854
                else
                  909
              else
                if key < 16844346430865 then
                  1303
                else
                  2096
          else
            if key < 16857108175505 then
              if key < 16855235903413 then
                if key < 16852644664578 then
                  695
                else
                  814
              else
                if key < 16857098764163 then
                  1698
                else
                  2241
            else
              if key < 16866852659645 then
                if key < 16865024633363 then
                  1168
                else
                  1616
              else
                if key < 16867448870582 then
                  890
                else
                  2023
      else
        if key < 16948110766914 then
          if key < 16890311120176 then
            if key < 16874354918191 then
              if key < 16872820102227 then
                if key < 16872463247410 then
                  2021
                else
                  487
              else
                if key < 16874289292277 then
                  2347
                else
                  114
            else
              if key < 16884903005083 then
                if key < 16878854326964 then
                  1593
                else
                  1081
              else
                if key < 16887396622020 then
                  763
                else
                  1904
          else
            if key < 16910983525507 then
              if key < 16903350364255 then
                if key < 16893816768933 then
                  1045
                else
                  1980
              else
                if key < 16908963913676 then
                  538
                else
                  1574
            else
              if key < 16927256885095 then
                if key < 16916050427396 then
                  2456
                else
                  1161
              else
                if key < 16928280632147 then
                  983
                else
                  363
        else
          if key < 16956643657701 then
            if key < 16956204149861 then
              if key < 16955844214133 then
                if key < 16948626809604 then
                  2391
                else
                  2162
              else
                if key < 16956038206523 then
                  2339
                else
                  582
            else
              if key < 16956643657634 then
                if key < 16956556732276 then
                  2462
                else
                  2638
              else
                if key < 16956643657639 then
                  2735
                else
                  2735
          else
            if key < 16956643657739 then
              if key < 16956643657729 then
                if key < 16956643657726 then
                  2735
                else
                  2735
              else
                if key < 16956643657730 then
                  2735
                else
                  2735
            else
              if key < 17019178557703 then
                if key < 16963822706026 then
                  2735
                else
                  285
              else
                if key < 17020039678334 then
                  791
                else
                  2457
  else
    if key < 17422944752988 then
      if key < 17277911532367 then
        if key < 17063516088636 then
          if key < 17038349185103 then
            if key < 17026883474410 then
              if key < 17025968900258 then
                if key < 17023816534601 then
                  2186
                else
                  775
              else
                if key < 17026555784777 then
                  259
                else
                  356
            else
              if key < 17030971965444 then
                if key < 17026897842730 then
                  190
                else
                  2624
              else
                if key < 17037753468069 then
                  540
                else
                  1802
          else
            if key < 17054549106444 then
              if key < 17045684401732 then
                if key < 17040190982448 then
                  1554
                else
                  1459
              else
                if key < 17045763419028 then
                  812
                else
                  219
            else
              if key < 17061247740139 then
                if key < 17057001354454 then
                  2662
                else
                  2075
              else
                if key < 17061598220207 then
                  1963
                else
                  1645
        else
          if key < 17256935716690 then
            if key < 17069542730920 then
              if key < 17064908668338 then
                if key < 17064583157642 then
                  1994
                else
                  693
              else
                if key < 17064993832633 then
                  1553
                else
                  2560
            else
              if key < 17078946415828 then
                if key < 17072335083415 then
                  1809
                else
                  730
              else
                if key < 17251824818959 then
                  2050
                else
                  2081
          else
            if key < 17267547009083 then
              if key < 17267197972289 then
                if key < 17259998870508 then
                  1673
                else
                  1924
              else
                if key < 17267225433892 then
                  342
                else
                  1922
            else
              if key < 17275016353679 then
                if key < 17271053989660 then
                  2331
                else
                  1763
              else
                if key < 17275557253369 then
                  2291
                else
                  453
      else
        if key < 17329048137703 then
          if key < 17298795764733 then
            if key < 17289952467361 then
              if key < 17286507726946 then
                if key < 17278707790478 then
                  969
                else
                  2366
              else
                if key < 17289019862361 then
                  1792
                else
                  2384
            else
              if key < 17294779030042 then
                if key < 17290786924411 then
                  2559
                else
                  232
              else
                if key < 17298677895758 then
                  2485
                else
                  303
          else
            if key < 17306862144148 then
              if key < 17306183478464 then
                if key < 17299933258163 then
                  1185
                else
                  1572
              else
                if key < 17306846790116 then
                  1275
                else
                  707
            else
              if key < 17312244802598 then
                if key < 17310389970857 then
                  1198
                else
                  1460
              else
                if key < 17313937228570 then
                  368
                else
                  1084
        else
          if key < 17404622134923 then
            if key < 17381733158302 then
              if key < 17374468860421 then
                if key < 17366507444896 then
                  881
                else
                  841
              else
                if key < 17378084789886 then
                  1967
                else
                  2702
            else
              if key < 17383661310663 then
                if key < 17382010592794 then
                  642
                else
                  1494
              else
                if key < 17402129799096 then
                  2655
                else
                  1872
          else
            if key < 17412689709726 then
              if key < 17410946435664 then
                if key < 17409102877396 then
                  218
                else
                  1819
              else
                if key < 17412582778321 then
                  1734
                else
                  97
            else
              if key < 17421180736105 then
                if key < 17421171267553 then
                  675
                else
                  1435
              else
                if key < 17422681963029 then
                  608
                else
                  2340
    else
      if key < 17581589579508 then
        if key < 17491827272113 then
          if key < 17447369021214 then
            if key < 17430610620148 then
              if key < 17423540403345 then
                if key < 17423003639164 then
                  793
                else
                  89
              else
                if key < 17427513394041 then
                  839
                else
                  2233
            else
              if key < 17445301447277 then
                if key < 17442838310269 then
                  1675
                else
                  1261
              else
                if key < 17446673967308 then
                  1608
                else
                  941
          else
            if key < 17453536755977 then
              if key < 17453165184589 then
                if key < 17452469507458 then
                  1527
                else
                  1833
              else
                if key < 17453263586395 then
                  2287
                else
                  837
            else
              if key < 17489070560854 then
                if key < 17488502777835 then
                  1580
                else
                  1121
              else
                if key < 17490067446632 then
                  550
                else
                  133
        else
          if key < 17513503551910 then
            if key < 17511422472296 then
              if key < 17499779126630 then
                if key < 17497911397014 then
                  1009
                else
                  2279
              else
                if key < 17503890480921 then
                  1624
                else
                  1655
            else
              if key < 17513503550365 then
                if key < 17513503550230 then
                  2382
                else
                  2756
              else
                if key < 17513503550404 then
                  2753
                else
                  2757
          else
            if key < 17513503552648 then
              if key < 17513503552616 then
                if key < 17513503552548 then
                  2750
                else
                  2752
              else
                if key < 17513503552633 then
                  2760
                else
                  2758
            else
              if key < 17513503552854 then
                if key < 17513503552852 then
                  2755
                else
                  2759
              else
                if key < 17514446139653 then
                  2751
                else
                  1391
      else
        if key < 17634986947072 then
          if key < 17610064802607 then
            if key < 17598690974095 then
              if key < 17595857534601 then
                if key < 17583699777835 then
                  126
                else
                  553
              else
                if key < 17595870227136 then
                  287
                else
                  1143
            else
              if key < 17601432385117 then
                if key < 17599815173860 then
                  691
                else
                  2628
              else
                if key < 17601817938546 then
                  2245
                else
                  570
          else
            if key < 17620475440084 then
              if key < 17610877306757 then
                if key < 17610648020229 then
                  572
                else
                  391
              else
                if key < 17613641865914 then
                  1801
                else
                  1566
            else
              if key < 17632063897463 then
                if key < 17627767725191 then
                  2119
                else
                  953
              else
                if key < 17632400163666 then
                  231
                else
                  2131
        else
          if key < 17656330240065 then
            if key < 17652118404864 then
              if key < 17636453795073 then
                if key < 17635580832632 then
                  155
                else
                  678
              else
                if key < 17649063412791 then
                  1450
                else
                  2183
            else
              if key < 17653708754852 then
                if key < 17652317553483 then
                  1351
                else
                  113
              else
                if key < 17655190854758 then
                  2688
                else
                  1233
          else
            if key < 17671921715044 then
              if key < 17665480720507 then
                if key < 17664934910866 then
                  1224
                else
                  1562
              else
                if key < 17666471424619 then
                  400
                else
                  1765
            else
              if key < 17682449309102 then
                if key < 17678982584084 then
                  2272
                else
                  1031
              else
                if key < 17683797954151 then
                  1665
                else
                  742

private def bucket13 (key : Nat) : Nat :=
  if key < 17904195587913 then
    if key < 17825736024857 then
      if key < 17795794013890 then
        if key < 17728412241832 then
          if key < 17711319556680 then
            if key < 17710340685765 then
              if key < 17709172024508 then
                186
              else
                2101
            else
              if key < 17710519288642 then
                439
              else
                1862
          else
            if key < 17714413334759 then
              if key < 17711439869447 then
                2083
              else
                2615
            else
              if key < 17720437283235 then
                1252
              else
                if key < 17724899165145 then
                  2625
                else
                  1289
        else
          if key < 17771126022390 then
            if key < 17764686670395 then
              if key < 17762650841040 then
                634
              else
                283
            else
              if key < 17764803649305 then
                2188
              else
                if key < 17767722427888 then
                  120
                else
                  799
          else
            if key < 17780926418414 then
              if key < 17772449365828 then
                2403
              else
                512
            else
              if key < 17785910069710 then
                2470
              else
                if key < 17793841182742 then
                  659
                else
                  915
      else
        if key < 17807876491632 then
          if key < 17807875719708 then
            if key < 17796124548666 then
              if key < 17795863719915 then
                2319
              else
                1559
            else
              if key < 17797093329617 then
                1485
              else
                if key < 17805940386042 then
                  1998
                else
                  2609
          else
            if key < 17807876491322 then
              if key < 17807876491296 then
                123
              else
                2740
            else
              if key < 17807876491323 then
                2740
              else
                if key < 17807876491330 then
                  2740
                else
                  2740
        else
          if key < 17807876491820 then
            if key < 17807876491773 then
              if key < 17807876491759 then
                2740
              else
                2740
            else
              if key < 17807876491776 then
                2740
              else
                if key < 17807876491779 then
                  2740
                else
                  2740
          else
            if key < 17823614543213 then
              if key < 17809372127927 then
                2740
              else
                308
            else
              if key < 17825139722441 then
                1016
              else
                if key < 17825545059734 then
                  2126
                else
                  883
    else
      if key < 17866354548369 then
        if key < 17828748231990 then
          if key < 17828748220771 then
            if key < 17828748220552 then
              if key < 17826566141923 then
                1738
              else
                555
            else
              if key < 17828748220578 then
                2765
              else
                2764
          else
            if key < 17828748231491 then
              if key < 17828748228304 then
                2768
              else
                2761
            else
              if key < 17828748231832 then
                2763
              else
                if key < 17828748231919 then
                  2771
                else
                  2769
        else
          if key < 17831844028486 then
            if key < 17828748233022 then
              if key < 17828748233014 then
                2766
              else
                2770
            else
              if key < 17831085706603 then
                2762
              else
                if key < 17831770754913 then
                  2301
                else
                  2242
          else
            if key < 17841527083896 then
              if key < 17841009856008 then
                1377
              else
                537
            else
              if key < 17844180978395 then
                1732
              else
                if key < 17864536744426 then
                  2454
                else
                  1169
      else
        if key < 17878921413205 then
          if key < 17876056088701 then
            if key < 17867301391847 then
              if key < 17866743990770 then
                158
              else
                462
            else
              if key < 17869001596735 then
                1488
              else
                if key < 17870286740954 then
                  1127
                else
                  234
          else
            if key < 17878921413171 then
              if key < 17877778947022 then
                405
              else
                1646
            else
              if key < 17878921413197 then
                2744
              else
                if key < 17878921413198 then
                  2744
                else
                  2744
        else
          if key < 17878921413695 then
            if key < 17878921413634 then
              if key < 17878921413507 then
                2744
              else
                2744
            else
              if key < 17878921413648 then
                2744
              else
                if key < 17878921413651 then
                  2744
                else
                  2744
          else
            if key < 17880806316948 then
              if key < 17879266940819 then
                2744
              else
                2668
            else
              if key < 17887067155354 then
                1347
              else
                if key < 17888968147422 then
                  1534
                else
                  1807
  else
    if key < 18168862588665 then
      if key < 17954605007445 then
        if key < 17951023227894 then
          if key < 17911776130577 then
            if key < 17907370744933 then
              if key < 17904207296180 then
                1145
              else
                2174
            else
              if key < 17911148176665 then
                1637
              else
                174
          else
            if key < 17946430981028 then
              if key < 17946383856845 then
                1954
              else
                1365
            else
              if key < 17947647104772 then
                2471
              else
                if key < 17949871916142 then
                  1385
                else
                  1517
        else
          if key < 17954605006955 then
            if key < 17954605006921 then
              if key < 17951582924740 then
                246
              else
                396
            else
              if key < 17954605006947 then
                2741
              else
                if key < 17954605006948 then
                  2741
                else
                  2741
          else
            if key < 17954605007398 then
              if key < 17954605007257 then
                2741
              else
                2741
            else
              if key < 17954605007401 then
                2741
              else
                if key < 17954605007404 then
                  2741
                else
                  2741
      else
        if key < 17987439634554 then
          if key < 17980562804291 then
            if key < 17970692514297 then
              if key < 17955555033795 then
                2741
              else
                1453
            else
              if key < 17978713800527 then
                694
              else
                if key < 17978975536609 then
                  2544
                else
                  1091
          else
            if key < 17987439626152 then
              if key < 17985063820903 then
                1677
              else
                1328
            else
              if key < 17987439626802 then
                2767
              else
                if key < 17987439627021 then
                  2765
                else
                  2768
        else
          if key < 17987439639264 then
            if key < 17987439638082 then
              if key < 17987439637741 then
                2761
              else
                2763
            else
              if key < 17987439638169 then
                2771
              else
                if key < 17987439638240 then
                  2769
                else
                  2766
          else
            if key < 17995536650952 then
              if key < 17987439639272 then
                2770
              else
                2762
            else
              if key < 17998177525915 then
                2421
              else
                if key < 17998208236928 then
                  1692
                else
                  2487
    else
      if key < 18220889602571 then
        if key < 18211859168982 then
          if key < 18201762154234 then
            if key < 18174290348869 then
              if key < 18169449520808 then
                2404
              else
                589
            else
              if key < 18178129225401 then
                1725
              else
                if key < 18185013326636 then
                  2520
                else
                  1530
          else
            if key < 18207327430961 then
              if key < 18201996373170 then
                629
              else
                1892
            else
              if key < 18209675653565 then
                214
              else
                if key < 18209992411047 then
                  445
                else
                  1685
        else
          if key < 18220889579021 then
            if key < 18220889537013 then
              if key < 18217664700382 then
                1535
              else
                1901
            else
              if key < 18220889540392 then
                2778
              else
                if key < 18220889541357 then
                  2775
                else
                  2779
          else
            if key < 18220889596660 then
              if key < 18220889594958 then
                2772
              else
                2774
            else
              if key < 18220889597096 then
                2782
              else
                if key < 18220889597451 then
                  2780
                else
                  2777
      else
        if key < 18229434797944 then
          if key < 18225552494259 then
            if key < 18221343020884 then
              if key < 18220889602614 then
                2781
              else
                2773
            else
              if key < 18221359215354 then
                887
              else
                if key < 18222305376698 then
                  1281
                else
                  2001
          else
            if key < 18225869691166 then
              if key < 18225841190440 then
                2140
              else
                2317
            else
              if key < 18228374564183 then
                2616
              else
                if key < 18228669653266 then
                  769
                else
                  334
        else
          if key < 18242586176291 then
            if key < 18230207175180 then
              if key < 18230057331480 then
                790
              else
                1941
            else
              if key < 18238007376695 then
                2538
              else
                if key < 18238723883169 then
                  1902
                else
                  947
          else
            if key < 18244525211994 then
              if key < 18244454272577 then
                1945
              else
                1413
            else
              if key < 18244831846680 then
                771
              else
                if key < 18248064320766 then
                  1653
                else
                  2360

def decodeKey (key : Nat) : Nat :=
  if key < 10008409438380 then
    if key < 4243704904889 then
      if key < 1779701805190 then
        bucket0 key
      else
        if key < 3101446010835 then
          bucket1 key
        else
          bucket2 key
    else
      if key < 7038430767009 then
        if key < 6032207648851 then
          bucket3 key
        else
          bucket4 key
      else
        if key < 8211903155272 then
          bucket5 key
        else
          bucket6 key
  else
    if key < 13460147409951 then
      if key < 11035588924338 then
        bucket7 key
      else
        if key < 12335739407220 then
          bucket8 key
        else
          bucket9 key
    else
      if key < 16511905222096 then
        if key < 15498985095548 then
          bucket10 key
        else
          bucket11 key
      else
        if key < 17683973529227 then
          bucket12 key
        else
          bucket13 key

def checked (a b : Fin 11) : Bool :=
  (List.range 256).all (fun phase => decodeKey (key a b phase) == label a b phase)

end Tangrams.ConcreteWindow
