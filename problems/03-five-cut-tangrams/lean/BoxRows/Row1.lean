import BoxCheckData
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 65536
namespace Tangrams.Certificate.Row1
open Tangrams.Boxes

private def data_1_0_s : Tree :=
(.splitStart 203 (.leaf ⟨78, 202, 257, 378, 365947996987⟩) (.splitEnd 335 (.splitEnd 297 (.splitStart 229 (.splitEnd 277 (.leaf ⟨204, 225, 257, 276, 219902255682⟩) (.leaf ⟨203, 228, 277, 296, 284061612843⟩)) (.splitEnd 278 (.splitStart 239 (.splitEnd 269 (.splitStart 234 (.leaf ⟨230, 233, 259, 262, 142292951842⟩) (.splitStart 237 (.leaf ⟨234, 234, 260, 260, 283771220275⟩) (.leaf ⟨237, 237, 257, 257, 73569219347⟩))) (.leaf ⟨231, 237, 269, 276, 150661570843⟩)) (.splitStart 247 (.splitEnd 271 (.leaf ⟨243, 244, 265, 266, 73303986709⟩) (.leaf ⟨239, 240, 271, 272, 150778025235⟩)) (.splitEnd 270 (.leaf ⟨247, 248, 263, 264, 73569276433⟩) (.leaf ⟨251, 252, 270, 271, 215034704161⟩)))) (.splitStart 244 (.leaf ⟨229, 243, 279, 292, 150897570739⟩) (.splitEnd 289 (.leaf ⟨244, 250, 278, 285, 215338926610⟩) (.leaf ⟨246, 254, 289, 296, 765345346339⟩))))) (.leaf ⟨203, 255, 297, 334, 220438151755⟩)) (.leaf ⟨203, 255, 335, 426, 219904981947⟩)))

theorem join_1_0_s : Certified 1 0 false :=
  ⟨data_1_0_s, by decide +kernel⟩

private def data_1_2_s : Tree :=
(.splitStart 201 (.leaf ⟨78, 200, 257, 377, 288898692155⟩) (.splitEnd 333 (.splitEnd 293 (.splitStart 227 (.splitEnd 274 (.leaf ⟨201, 224, 257, 273, 426060685891⟩) (.leaf ⟨202, 226, 274, 292, 216212906533⟩)) (.splitEnd 279 (.splitEnd 268 (.splitStart 236 (.splitStart 233 (.leaf ⟨230, 230, 262, 262, 283770991139⟩) (.splitStart 234 (.leaf ⟨233, 233, 259, 259, 142293013282⟩) (.leaf ⟨234, 234, 260, 260, 283771220275⟩))) (.splitStart 247 (.splitEnd 266 (.leaf ⟨237, 237, 257, 257, 73569219347⟩) (.leaf ⟨236, 236, 266, 266, 81942094123⟩)) (.leaf ⟨247, 248, 263, 264, 73569276433⟩))) (.splitStart 243 (.splitStart 241 (.leaf ⟨231, 231, 275, 275, 146893025826⟩) (.splitEnd 276 (.leaf ⟨241, 241, 273, 273, 146332214546⟩) (.residual 242 34))) (.splitEnd 271 (.leaf ⟨244, 246, 268, 270, 146332197171⟩) (.splitEnd 277 (.residual 245 26) (.residual 243 34))))) (.splitStart 238 (.splitEnd 285 (.splitStart 234 (.leaf ⟨227, 233, 279, 283, 765365793570⟩) (.leaf ⟨234, 237, 281, 284, 116537776947⟩)) (.leaf ⟨228, 235, 285, 290, 350882071474⟩)) (.splitStart 251 (.splitEnd 287 (.leaf ⟨238, 240, 280, 286, 116537795859⟩) (.leaf ⟨239, 246, 287, 292, 159369015715⟩)) (.splitEnd 288 (.splitEnd 287 (.leaf ⟨255, 255, 279, 279, 283771023892⟩) (.leaf ⟨251, 251, 287, 287, 84608692760⟩)) (.leaf ⟨252, 254, 288, 290, 84608692757⟩)))))) (.leaf ⟨201, 255, 293, 332, 219666723397⟩)) (.leaf ⟨201, 255, 333, 431, 292934106043⟩)))

theorem join_1_2_s : Certified 1 2 false :=
  ⟨data_1_2_s, by decide +kernel⟩

private def data_1_2_i : Tree :=
(.splitStart 81 (.splitEnd 137 (.splitEnd 94 (.splitEnd 69 (.splitStart 17 (.splitEnd 42 (.splitEnd 30 (.splitStart 8 (.splitStart 1 (.leaf ⟨0, 0, 28, 28, 215572656417⟩) (.splitStart 6 (.leaf ⟨1, 1, 29, 29, 213426180626⟩) (.leaf ⟨6, 6, 24, 24, 142288818961⟩))) (.splitStart 9 (.residual 8 18) (.splitStart 11 (.leaf ⟨9, 9, 27, 27, 73854423570⟩) (.leaf ⟨11, 11, 25, 25, 73570259233⟩)))) (.splitStart 7 (.splitEnd 31 (.leaf ⟨2, 2, 30, 30, 150778089762⟩) (.splitEnd 40 (.leaf ⟨3, 3, 31, 31, 150612324641⟩) (.leaf ⟨4, 4, 40, 40, 216127419170⟩))) (.splitStart 13 (.leaf ⟨7, 7, 35, 35, 353078751537⟩) (.splitStart 14 (.residual 13 26) (.residual 14 24))))) (.splitEnd 54 (.leaf ⟨0, 12, 42, 50, 150946927139⟩) (.leaf ⟨0, 15, 54, 66, 284040570171⟩))) (.splitStart 28 (.splitEnd 52 (.splitStart 23 (.leaf ⟨17, 19, 48, 51, 211010277941⟩) (.splitEnd 46 (.leaf ⟨25, 25, 43, 43, 142558171682⟩) (.leaf ⟨23, 24, 46, 47, 211010327331⟩))) (.splitEnd 65 (.leaf ⟨17, 26, 52, 63, 284309001265⟩) (.leaf ⟨18, 27, 65, 68, 146603651627⟩))) (.splitStart 40 (.splitEnd 59 (.splitStart 32 (.leaf ⟨28, 28, 50, 50, 211010261267⟩) (.splitStart 39 (.leaf ⟨32, 32, 58, 58, 77881020715⟩) (.leaf ⟨39, 39, 55, 55, 73300779282⟩))) (.leaf ⟨28, 34, 59, 64, 146635170353⟩)) (.splitEnd 64 (.splitEnd 54 (.leaf ⟨41, 41, 53, 53, 73300775185⟩) (.splitStart 49 (.leaf ⟨40, 40, 54, 54, 73300775442⟩) (.leaf ⟨49, 49, 63, 63, 73300840977⟩))) (.splitStart 50 (.leaf ⟨42, 48, 66, 68, 77882073361⟩) (.splitEnd 67 (.leaf ⟨50, 50, 64, 64, 73300779297⟩) (.leaf ⟨51, 51, 67, 67, 77596791314⟩))))))) (.splitStart 34 (.leaf ⟨0, 31, 69, 93, 146903548475⟩) (.splitStart 50 (.splitEnd 77 (.splitStart 41 (.leaf ⟨35, 40, 72, 76, 215202542130⟩) (.splitStart 46 (.leaf ⟨41, 41, 75, 75, 150896525851⟩) (.leaf ⟨46, 47, 69, 74, 77614682643⟩))) (.leaf ⟨34, 49, 77, 90, 288335479330⟩)) (.splitStart 61 (.splitEnd 83 (.splitStart 54 (.leaf ⟨53, 53, 75, 75, 215051473937⟩) (.splitStart 60 (.leaf ⟨54, 54, 76, 76, 150879670593⟩) (.leaf ⟨60, 60, 78, 78, 146584703505⟩))) (.leaf ⟨50, 57, 83, 92, 78186160418⟩)) (.splitEnd 88 (.splitEnd 86 (.leaf ⟨61, 61, 81, 81, 77881020705⟩) (.leaf ⟨63, 64, 86, 87, 146335211810⟩)) (.splitStart 66 (.leaf ⟨62, 65, 88, 89, 215304380962⟩) (.splitStart 67 (.leaf ⟨66, 66, 90, 90, 279728828946⟩) (.residual 67 24)))))))) (.splitStart 42 (.leaf ⟨0, 41, 94, 136, 215609459899⟩) (.splitEnd 116 (.splitStart 58 (.leaf ⟨42, 57, 95, 115, 220168598331⟩) (.splitStart 68 (.leaf ⟨58, 67, 94, 110, 220168598306⟩) (.splitEnd 104 (.splitEnd 96 (.leaf ⟨69, 69, 95, 95, 73890079538⟩) (.splitEnd 103 (.leaf ⟨68, 68, 96, 96, 77598038817⟩) (.leaf ⟨73, 73, 103, 103, 146601488699⟩))) (.leaf ⟨70, 75, 104, 107, 146349824802⟩)))) (.leaf ⟨42, 79, 116, 136, 210757706555⟩)))) (.leaf ⟨0, 80, 137, 252, 357375816891⟩)) (.splitStart 128 (.splitEnd 185 (.splitEnd 146 (.splitEnd 130 (.splitEnd 114 (.splitStart 85 (.splitEnd 100 (.leaf ⟨82, 83, 98, 99, 77595742497⟩) (.splitEnd 101 (.leaf ⟨84, 84, 100, 100, 73569210642⟩) (.splitEnd 113 (.leaf ⟨81, 81, 101, 101, 77612519954⟩) (.leaf ⟨83, 83, 113, 113, 77613637947⟩)))) (.splitStart 90 (.splitEnd 110 (.leaf ⟨88, 88, 102, 102, 142288687393⟩) (.leaf ⟨85, 86, 110, 111, 146585817618⟩)) (.splitStart 91 (.leaf ⟨90, 90, 108, 108, 77881086225⟩) (.splitStart 99 (.leaf ⟨91, 91, 109, 109, 142306521361⟩) (.leaf ⟨99, 99, 113, 113, 73318605073⟩))))) (.splitStart 96 (.splitStart 87 (.leaf ⟨81, 84, 114, 120, 142037099819⟩) (.splitEnd 122 (.leaf ⟨87, 88, 117, 118, 142021305131⟩) (.leaf ⟨93, 94, 122, 127, 91017589331⟩))) (.splitEnd 118 (.splitStart 97 (.leaf ⟨96, 96, 116, 116, 73317622291⟩) (.splitStart 98 (.leaf ⟨97, 97, 115, 115, 73317622305⟩) (.leaf ⟨98, 98, 114, 114, 73317622034⟩))) (.splitEnd 120 (.leaf ⟨101, 102, 118, 119, 142288691490⟩) (.splitEnd 129 (.leaf ⟨100, 100, 120, 120, 146315285026⟩) (.leaf ⟨107, 107, 129, 129, 215036866849⟩)))))) (.splitStart 101 (.splitStart 89 (.leaf ⟨81, 88, 137, 144, 216428523963⟩) (.leaf ⟨89, 100, 130, 145, 215372337716⟩)) (.splitStart 110 (.splitEnd 136 (.splitStart 108 (.leaf ⟨103, 103, 135, 135, 78167223089⟩) (.leaf ⟨108, 109, 130, 131, 219598234385⟩)) (.leaf ⟨101, 104, 136, 144, 146752606499⟩)) (.splitStart 117 (.splitEnd 139 (.leaf ⟨110, 110, 138, 138, 211311276593⟩) (.splitEnd 145 (.leaf ⟨111, 111, 139, 139, 219365384995⟩) (.leaf ⟨115, 115, 145, 145, 151147254308⟩))) (.splitEnd 141 (.splitStart 120 (.residual 117 20) (.leaf ⟨120, 120, 140, 140, 78166180129⟩)) (.leaf ⟨118, 119, 141, 144, 146885656866⟩)))))) (.splitStart 104 (.leaf ⟨82, 103, 146, 183, 219887641179⟩) (.splitEnd 165 (.splitStart 116 (.leaf ⟨104, 114, 146, 164, 219617108530⟩) (.splitStart 123 (.leaf ⟨116, 122, 159, 162, 215589528379⟩) (.leaf ⟨123, 127, 151, 155, 146349962017⟩))) (.leaf ⟨107, 127, 165, 184, 142305538747⟩)))) (.leaf ⟨81, 127, 185, 256, 769944400827⟩)) (.splitStart 162 (.splitEnd 209 (.splitEnd 182 (.splitStart 138 (.splitEnd 163 (.splitEnd 154 (.splitStart 130 (.leaf ⟨129, 129, 149, 149, 142558302513⟩) (.splitStart 134 (.residual 130 18) (.residual 134 16))) (.splitStart 132 (.leaf ⟨128, 128, 154, 154, 142558302514⟩) (.leaf ⟨132, 137, 156, 159, 77629362963⟩))) (.leaf ⟨129, 136, 163, 181, 142323364643⟩)) (.splitStart 146 (.splitEnd 173 (.splitEnd 167 (.leaf ⟨138, 138, 158, 158, 142288757266⟩) (.leaf ⟨139, 142, 167, 168, 146584707634⟩)) (.leaf ⟨143, 145, 173, 175, 146333049371⟩)) (.splitStart 149 (.leaf ⟨146, 148, 169, 176, 77613572642⟩) (.splitStart 156 (.leaf ⟨149, 155, 179, 181, 146315285026⟩) (.leaf ⟨156, 161, 177, 180, 211009212945⟩))))) (.splitStart 145 (.leaf ⟨128, 143, 182, 208, 215589470763⟩) (.splitEnd 199 (.splitStart 152 (.leaf ⟨145, 150, 182, 196, 211295539755⟩) (.leaf ⟨152, 160, 184, 194, 146349957411⟩)) (.leaf ⟨146, 161, 199, 208, 219887637170⟩)))) (.leaf ⟨128, 161, 209, 256, 150914480955⟩)) (.splitEnd 234 (.splitEnd 216 (.splitEnd 203 (.splitEnd 195 (.splitEnd 191 (.splitEnd 187 (.leaf ⟨162, 162, 178, 178, 142037094689⟩) (.leaf ⟨166, 167, 187, 190, 146583786002⟩)) (.leaf ⟨163, 165, 191, 193, 78032015649⟩)) (.splitStart 173 (.leaf ⟨162, 172, 196, 202, 146604691761⟩) (.splitEnd 201 (.leaf ⟨173, 175, 195, 197, 77613642258⟩) (.leaf ⟨178, 179, 201, 202, 82428633681⟩)))) (.splitStart 180 (.splitStart 171 (.leaf ⟨165, 170, 205, 215, 215907126034⟩) (.leaf ⟨171, 177, 203, 207, 219346511137⟩)) (.splitStart 184 (.leaf ⟨180, 182, 208, 210, 142590743075⟩) (.leaf ⟨184, 191, 212, 215, 215069303060⟩)))) (.splitStart 190 (.splitStart 175 (.leaf ⟨163, 173, 216, 229, 228222845771⟩) (.leaf ⟨175, 188, 217, 232, 151686030403⟩)) (.splitStart 200 (.splitEnd 222 (.leaf ⟨190, 196, 216, 221, 86471021089⟩) (.leaf ⟨192, 197, 222, 229, 150628020514⟩)) (.splitEnd 230 (.splitStart 201 (.leaf ⟨200, 200, 218, 218, 73569341746⟩) (.splitStart 205 (.leaf ⟨201, 201, 217, 217, 73569341745⟩) (.leaf ⟨205, 205, 219, 219, 73317552657⟩))) (.splitStart 210 (.leaf ⟨208, 209, 230, 231, 159217029393⟩) (.splitStart 211 (.leaf ⟨210, 210, 232, 232, 284828971281⟩) (.leaf ⟨211, 211, 233, 233, 86521287441⟩))))))) (.splitStart 194 (.leaf ⟨162, 193, 234, 256, 284578428203⟩) (.splitStart 216 (.splitStart 203 (.leaf ⟨194, 202, 234, 251, 149017469731⟩) (.splitEnd 240 (.splitStart 213 (.leaf ⟨203, 203, 235, 235, 155240739090⟩) (.leaf ⟨213, 214, 236, 237, 142071894306⟩)) (.leaf ⟨204, 210, 240, 252, 147141567010⟩))) (.splitStart 225 (.splitEnd 246 (.splitEnd 241 (.leaf ⟨221, 221, 239, 239, 73317560852⟩) (.splitStart 220 (.leaf ⟨219, 219, 241, 241, 73317568834⟩) (.leaf ⟨220, 220, 242, 242, 73300845845⟩))) (.splitStart 222 (.splitStart 221 (.leaf ⟨216, 216, 246, 246, 146869984018⟩) (.leaf ⟨221, 221, 251, 251, 142306644283⟩)) (.leaf ⟨222, 224, 248, 250, 146852160290⟩))) (.splitStart 229 (.splitEnd 254 (.leaf ⟨225, 225, 243, 243, 142020321569⟩) (.leaf ⟨227, 228, 254, 255, 142306648611⟩)) (.splitStart 238 (.leaf ⟨229, 232, 252, 253, 146333118739⟩) (.splitEnd 256 (.leaf ⟨239, 239, 251, 251, 73300775185⟩) (.leaf ⟨238, 238, 256, 256, 142020321554⟩)))))))))))

theorem join_1_2_i : Certified 1 2 true :=
  ⟨data_1_2_i, by decide +kernel⟩

private def data_1_3_s : Tree :=
(.splitStart 203 (.leaf ⟨78, 202, 257, 379, 288908133819⟩) (.splitEnd 337 (.splitEnd 295 (.splitStart 231 (.splitEnd 275 (.splitStart 213 (.leaf ⟨203, 212, 258, 268, 286473200955⟩) (.splitStart 221 (.leaf ⟨213, 217, 257, 273, 219902255675⟩) (.leaf ⟨221, 230, 262, 271, 353046311459⟩))) (.leaf ⟨204, 229, 275, 294, 150915494715⟩)) (.splitEnd 281 (.splitEnd 269 (.splitStart 240 (.splitEnd 260 (.splitStart 237 (.leaf ⟨233, 233, 259, 259, 142293013282⟩) (.leaf ⟨237, 237, 257, 257, 73569219347⟩)) (.leaf ⟨234, 235, 260, 267, 283771212594⟩)) (.splitStart 247 (.splitStart 245 (.leaf ⟨240, 240, 268, 268, 211561817363⟩) (.leaf ⟨245, 245, 265, 265, 73303986708⟩)) (.leaf ⟨247, 248, 263, 264, 73569276433⟩))) (.splitStart 241 (.leaf ⟨234, 239, 269, 280, 147405816369⟩) (.splitStart 250 (.leaf ⟨241, 244, 274, 275, 150896714021⟩) (.leaf ⟨250, 251, 269, 270, 77865230865⟩)))) (.leaf ⟨231, 254, 281, 294, 215069434405⟩))) (.leaf ⟨203, 254, 295, 336, 219619283515⟩)) (.leaf ⟨203, 255, 337, 428, 288647527355⟩)))

theorem join_1_3_s : Certified 1 3 false :=
  ⟨data_1_3_s, by decide +kernel⟩

private def data_1_4_s : Tree :=
(.splitStart 203 (.leaf ⟨78, 202, 257, 374, 228509043515⟩) (.splitEnd 334 (.splitEnd 296 (.splitStart 230 (.splitEnd 276 (.leaf ⟨203, 225, 257, 275, 219902255682⟩) (.leaf ⟨203, 229, 276, 295, 220172858171⟩)) (.splitEnd 279 (.splitStart 242 (.splitEnd 267 (.splitStart 234 (.leaf ⟨230, 233, 259, 262, 142292951842⟩) (.splitStart 237 (.leaf ⟨234, 234, 260, 260, 283771220275⟩) (.leaf ⟨237, 237, 257, 257, 73569219347⟩))) (.splitStart 236 (.leaf ⟨231, 235, 267, 277, 90750268210⟩) (.leaf ⟨236, 241, 268, 275, 146856350291⟩))) (.splitEnd 271 (.splitEnd 265 (.leaf ⟨247, 248, 263, 264, 73569276433⟩) (.splitStart 250 (.leaf ⟨245, 245, 265, 265, 73303986708⟩) (.leaf ⟨250, 250, 270, 270, 77865230866⟩))) (.leaf ⟨242, 249, 271, 274, 146600448530⟩))) (.splitStart 244 (.leaf ⟨232, 243, 282, 295, 254530622003⟩) (.splitEnd 283 (.splitStart 254 (.splitStart 253 (.residual 252 30) (.residual 253 28)) (.splitStart 255 (.leaf ⟨254, 254, 280, 280, 215655452961⟩) (.leaf ⟨255, 255, 279, 279, 210778525970⟩))) (.splitEnd 293 (.splitStart 251 (.leaf ⟨246, 246, 288, 288, 160578277675⟩) (.leaf ⟨251, 251, 283, 283, 426108916033⟩)) (.leaf ⟨244, 245, 293, 294, 146654081595⟩)))))) (.splitStart 229 (.leaf ⟨203, 228, 296, 333, 288656440251⟩) (.leaf ⟨229, 255, 296, 333, 288658502964⟩))) (.leaf ⟨203, 255, 334, 432, 220456532923⟩)))

theorem join_1_4_s : Certified 1 4 false :=
  ⟨data_1_4_s, by decide +kernel⟩

private def data_1_5_s : Tree :=
(.splitStart 204 (.leaf ⟨78, 203, 257, 379, 289159791803⟩) (.splitEnd 333 (.splitEnd 296 (.splitStart 229 (.leaf ⟨204, 228, 257, 294, 151182844451⟩) (.splitEnd 277 (.splitStart 242 (.splitEnd 262 (.splitStart 234 (.leaf ⟨233, 233, 259, 259, 142293013282⟩) (.splitStart 237 (.leaf ⟨234, 234, 260, 260, 283771220275⟩) (.leaf ⟨237, 237, 257, 257, 73569219347⟩))) (.splitEnd 274 (.splitStart 241 (.leaf ⟨230, 230, 262, 262, 283770991139⟩) (.leaf ⟨241, 241, 273, 273, 142037041691⟩)) (.leaf ⟨239, 240, 274, 275, 142054007067⟩))) (.splitEnd 271 (.splitStart 248 (.leaf ⟨246, 247, 263, 268, 73318666770⟩) (.splitStart 254 (.leaf ⟨248, 248, 264, 264, 77595808273⟩) (.leaf ⟨254, 254, 266, 266, 73300775185⟩))) (.leaf ⟨242, 251, 271, 276, 142021313041⟩))) (.splitStart 244 (.leaf ⟨229, 241, 279, 293, 219632776491⟩) (.splitEnd 285 (.leaf ⟨249, 253, 277, 280, 150878691618⟩) (.leaf ⟨244, 255, 285, 292, 146886828836⟩))))) (.leaf ⟨204, 255, 296, 332, 215875990075⟩)) (.leaf ⟨204, 255, 333, 433, 288889748411⟩)))

theorem join_1_5_s : Certified 1 5 false :=
  ⟨data_1_5_s, by decide +kernel⟩

private def data_1_6_s : Tree :=
(.splitStart 204 (.leaf ⟨78, 203, 257, 377, 285133259963⟩) (.splitEnd 336 (.splitEnd 296 (.splitStart 230 (.splitEnd 278 (.leaf ⟨208, 227, 257, 277, 151182840612⟩) (.leaf ⟨204, 229, 278, 294, 219634942651⟩)) (.splitEnd 277 (.splitStart 245 (.splitEnd 268 (.splitStart 234 (.leaf ⟨230, 233, 259, 262, 142292951842⟩) (.splitStart 237 (.leaf ⟨234, 234, 260, 260, 283771220275⟩) (.leaf ⟨237, 237, 257, 257, 73569219347⟩))) (.splitStart 239 (.leaf ⟨232, 236, 268, 272, 219365318955⟩) (.leaf ⟨239, 244, 271, 276, 151149285909⟩))) (.splitStart 250 (.splitStart 247 (.leaf ⟨245, 246, 265, 266, 73303986707⟩) (.leaf ⟨247, 248, 263, 264, 73569276433⟩)) (.splitStart 252 (.leaf ⟨250, 251, 270, 271, 142573974033⟩) (.splitStart 255 (.residual 252 20) (.residual 255 18))))) (.splitStart 247 (.leaf ⟨230, 243, 277, 294, 150914409011⟩) (.leaf ⟨247, 254, 279, 295, 73857634850⟩)))) (.leaf ⟨204, 255, 296, 335, 224179598139⟩)) (.leaf ⟨204, 255, 336, 429, 254531058619⟩)))

theorem join_1_6_s : Certified 1 6 false :=
  ⟨data_1_6_s, by decide +kernel⟩

private def data_1_7_s : Tree :=
(.splitStart 201 (.leaf ⟨78, 200, 257, 380, 293471540411⟩) (.splitEnd 336 (.splitEnd 295 (.splitStart 229 (.leaf ⟨201, 228, 257, 294, 146904589091⟩) (.splitEnd 277 (.splitStart 244 (.splitEnd 270 (.splitStart 234 (.leaf ⟨230, 233, 259, 262, 142292951842⟩) (.splitStart 237 (.leaf ⟨234, 234, 260, 260, 283771220275⟩) (.leaf ⟨237, 237, 257, 257, 73569219347⟩))) (.leaf ⟨229, 239, 270, 276, 219900093746⟩)) (.splitStart 250 (.splitStart 247 (.leaf ⟨244, 245, 265, 266, 73303986708⟩) (.leaf ⟨247, 248, 263, 264, 73569276433⟩)) (.splitStart 253 (.leaf ⟨250, 251, 271, 272, 215034831377⟩) (.splitEnd 273 (.leaf ⟨255, 255, 269, 269, 142288687378⟩) (.splitStart 254 (.leaf ⟨253, 253, 273, 273, 211293377299⟩) (.residual 254 20)))))) (.splitStart 240 (.leaf ⟨229, 237, 277, 290, 215607484971⟩) (.leaf ⟨240, 253, 282, 294, 151166005555⟩)))) (.leaf ⟨201, 255, 295, 335, 219918054459⟩)) (.leaf ⟨201, 255, 336, 431, 219928050619⟩)))

theorem join_1_7_s : Certified 1 7 false :=
  ⟨data_1_7_s, by decide +kernel⟩

private def data_1_8_s : Tree :=
(.splitStart 201 (.leaf ⟨78, 200, 257, 374, 219920225467⟩) (.splitEnd 335 (.splitEnd 295 (.splitStart 227 (.leaf ⟨201, 226, 257, 293, 151182779173⟩) (.splitEnd 276 (.splitStart 239 (.splitEnd 262 (.splitStart 234 (.leaf ⟨233, 233, 259, 259, 142293013282⟩) (.splitStart 237 (.leaf ⟨234, 234, 260, 260, 283771220275⟩) (.leaf ⟨237, 237, 257, 257, 73569219347⟩))) (.splitStart 236 (.leaf ⟨228, 230, 262, 266, 73605001763⟩) (.leaf ⟨236, 237, 268, 269, 81942094107⟩))) (.splitStart 247 (.leaf ⟨239, 244, 270, 275, 215323120149⟩) (.splitEnd 266 (.leaf ⟨247, 248, 263, 264, 73569276433⟩) (.splitEnd 275 (.leaf ⟨254, 254, 266, 266, 73300775185⟩) (.leaf ⟨251, 251, 275, 275, 146619376418⟩))))) (.splitStart 238 (.leaf ⟨227, 236, 276, 292, 146888008251⟩) (.splitEnd 283 (.splitStart 243 (.leaf ⟨238, 242, 278, 280, 146602599467⟩) (.splitStart 252 (.leaf ⟨243, 243, 279, 279, 146602660443⟩) (.splitEnd 281 (.leaf ⟨252, 252, 276, 276, 146619376417⟩) (.leaf ⟨255, 255, 281, 281, 146602660371⟩)))) (.leaf ⟨238, 253, 283, 294, 146601554498⟩))))) (.leaf ⟨201, 255, 295, 334, 219902329413⟩)) (.leaf ⟨201, 255, 335, 428, 494799666107⟩)))

theorem join_1_8_s : Certified 1 8 false :=
  ⟨data_1_8_s, by decide +kernel⟩

private def data_1_9_s : Tree :=
(.splitStart 204 (.leaf ⟨78, 203, 257, 381, 289159791803⟩) (.splitEnd 331 (.splitEnd 295 (.splitStart 228 (.splitEnd 275 (.leaf ⟨206, 224, 257, 274, 219902255683⟩) (.leaf ⟨204, 227, 275, 294, 220187601707⟩)) (.splitEnd 279 (.splitEnd 267 (.splitStart 237 (.splitStart 233 (.leaf ⟨230, 230, 262, 262, 283770991139⟩) (.splitStart 234 (.leaf ⟨233, 233, 259, 259, 142293013282⟩) (.leaf ⟨234, 234, 260, 260, 283771220275⟩))) (.splitStart 248 (.splitStart 247 (.leaf ⟨237, 237, 257, 257, 73569219347⟩) (.leaf ⟨247, 247, 263, 263, 73569276434⟩)) (.leaf ⟨248, 250, 264, 266, 73317552658⟩))) (.splitStart 244 (.leaf ⟨236, 241, 270, 277, 219870794323⟩) (.splitEnd 272 (.splitStart 249 (.leaf ⟨245, 245, 269, 269, 73840857620⟩) (.leaf ⟨249, 249, 267, 267, 73569214753⟩)) (.leaf ⟨244, 246, 272, 278, 78434869539⟩)))) (.splitStart 245 (.splitStart 236 (.leaf ⟨228, 232, 281, 286, 421774107707⟩) (.leaf ⟨236, 243, 279, 290, 228458701393⟩)) (.splitStart 252 (.leaf ⟨245, 251, 283, 292, 232520880946⟩) (.leaf ⟨252, 255, 282, 287, 159470924081⟩))))) (.leaf ⟨204, 255, 295, 330, 151184946260⟩)) (.leaf ⟨204, 255, 331, 427, 151451843515⟩)))

theorem join_1_9_s : Certified 1 9 false :=
  ⟨data_1_9_s, by decide +kernel⟩

private def data_1_10_s : Tree :=
(.splitStart 202 (.leaf ⟨78, 201, 257, 375, 155779814331⟩) (.splitEnd 334 (.splitEnd 296 (.splitStart 228 (.leaf ⟨202, 227, 257, 295, 219902255908⟩) (.splitEnd 281 (.splitStart 244 (.splitEnd 266 (.splitStart 234 (.leaf ⟨230, 233, 259, 262, 142292951842⟩) (.splitStart 237 (.leaf ⟨234, 234, 260, 260, 283771220275⟩) (.leaf ⟨237, 237, 257, 257, 73569219347⟩))) (.splitStart 236 (.leaf ⟨228, 231, 271, 274, 73889035563⟩) (.splitEnd 279 (.leaf ⟨236, 236, 266, 266, 81942094123⟩) (.leaf ⟨241, 241, 279, 279, 146484052507⟩)))) (.splitEnd 273 (.splitEnd 267 (.leaf ⟨247, 248, 263, 264, 73569276433⟩) (.leaf ⟨244, 245, 267, 268, 73572421924⟩)) (.splitStart 254 (.leaf ⟨244, 246, 276, 280, 146349891883⟩) (.leaf ⟨254, 255, 273, 274, 146583720465⟩)))) (.splitStart 240 (.leaf ⟨228, 239, 282, 294, 215337870267⟩) (.splitStart 251 (.leaf ⟨240, 249, 281, 290, 150913299507⟩) (.leaf ⟨251, 255, 285, 294, 146601551138⟩))))) (.leaf ⟨202, 251, 296, 333, 222049747499⟩)) (.leaf ⟨202, 255, 334, 423, 301508311995⟩)))

theorem join_1_10_s : Certified 1 10 false :=
  ⟨data_1_10_s, by decide +kernel⟩

private def data_1_11_s : Tree :=
(.splitStart 203 (.leaf ⟨78, 202, 257, 376, 289159730619⟩) (.splitEnd 332 (.splitEnd 296 (.splitStart 230 (.splitEnd 275 (.leaf ⟨203, 224, 257, 274, 219902255683⟩) (.leaf ⟨208, 229, 275, 292, 219618194235⟩)) (.splitEnd 276 (.splitStart 245 (.splitEnd 262 (.splitStart 234 (.leaf ⟨233, 233, 259, 259, 142293013282⟩) (.splitStart 237 (.leaf ⟨234, 234, 260, 260, 283771220275⟩) (.leaf ⟨237, 237, 257, 257, 73569219347⟩))) (.splitStart 240 (.splitEnd 271 (.leaf ⟨230, 230, 262, 262, 283770991139⟩) (.leaf ⟨235, 235, 271, 271, 78166438459⟩)) (.leaf ⟨240, 241, 269, 270, 219397887250⟩))) (.splitEnd 266 (.splitStart 247 (.leaf ⟨245, 245, 265, 265, 73303986708⟩) (.leaf ⟨247, 248, 263, 264, 73569276433⟩)) (.splitEnd 274 (.splitEnd 273 (.leaf ⟨246, 246, 266, 266, 73319715347⟩) (.leaf ⟨249, 249, 273, 273, 77882073650⟩)) (.leaf ⟨250, 253, 274, 275, 210757624370⟩)))) (.splitStart 239 (.leaf ⟨230, 238, 276, 291, 215321105195⟩) (.splitEnd 283 (.splitStart 251 (.leaf ⟨239, 246, 277, 282, 142575018795⟩) (.leaf ⟨251, 252, 276, 277, 73587106338⟩)) (.leaf ⟨244, 255, 283, 295, 146618331700⟩))))) (.leaf ⟨203, 254, 296, 331, 156031464533⟩)) (.leaf ⟨203, 255, 332, 433, 362038999995⟩)))

theorem join_1_11_s : Certified 1 11 false :=
  ⟨data_1_11_s, by decide +kernel⟩

private def data_1_12_s : Tree :=
(.splitStart 203 (.leaf ⟨78, 202, 257, 376, 284613232059⟩) (.splitEnd 334 (.splitEnd 296 (.splitStart 229 (.leaf ⟨203, 228, 257, 295, 151182844451⟩) (.splitEnd 276 (.splitStart 247 (.splitEnd 268 (.splitStart 234 (.leaf ⟨230, 233, 259, 262, 142292951842⟩) (.splitStart 237 (.leaf ⟨234, 234, 260, 260, 283771220275⟩) (.leaf ⟨237, 237, 257, 257, 73569219347⟩))) (.splitStart 236 (.leaf ⟨229, 232, 273, 274, 211294036795⟩) (.splitStart 245 (.leaf ⟨236, 236, 268, 268, 81942094123⟩) (.leaf ⟨245, 245, 269, 269, 73303986708⟩)))) (.splitEnd 272 (.splitEnd 266 (.leaf ⟨247, 248, 263, 264, 73569276433⟩) (.splitStart 254 (.leaf ⟨249, 249, 271, 271, 142021435681⟩) (.leaf ⟨254, 254, 266, 266, 73300775185⟩))) (.leaf ⟨250, 255, 272, 275, 73335378211⟩))) (.splitStart 242 (.leaf ⟨230, 241, 276, 295, 421499380051⟩) (.splitEnd 285 (.leaf ⟨242, 251, 277, 282, 146886758739⟩) (.leaf ⟨247, 254, 285, 293, 150930133538⟩))))) (.leaf ⟨203, 255, 296, 333, 366215389780⟩)) (.leaf ⟨203, 255, 334, 431, 155764636603⟩)))

theorem join_1_12_s : Certified 1 12 false :=
  ⟨data_1_12_s, by decide +kernel⟩

private def data_1_13_s : Tree :=
(.splitStart 202 (.leaf ⟨78, 201, 257, 377, 288638718907⟩) (.splitEnd 331 (.splitEnd 293 (.splitStart 229 (.leaf ⟨202, 228, 257, 292, 151182844451⟩) (.splitEnd 276 (.splitStart 239 (.splitEnd 262 (.splitStart 234 (.leaf ⟨233, 233, 259, 259, 142293013282⟩) (.splitStart 237 (.leaf ⟨234, 234, 260, 260, 283771220275⟩) (.leaf ⟨237, 237, 257, 257, 73569219347⟩))) (.splitEnd 270 (.leaf ⟨230, 232, 262, 268, 352744321827⟩) (.leaf ⟨231, 238, 270, 275, 146349040155⟩))) (.splitStart 251 (.splitStart 247 (.leaf ⟨239, 243, 269, 271, 73841910097⟩) (.leaf ⟨247, 248, 263, 264, 73569276433⟩)) (.splitStart 254 (.leaf ⟨251, 252, 268, 269, 77596791058⟩) (.leaf ⟨254, 255, 266, 267, 73300775185⟩)))) (.splitStart 241 (.leaf ⟨229, 240, 279, 290, 219885483323⟩) (.splitEnd 283 (.splitStart 244 (.leaf ⟨241, 242, 276, 277, 215304180779⟩) (.leaf ⟨244, 254, 278, 282, 146870968597⟩)) (.leaf ⟨248, 253, 283, 292, 146618397490⟩))))) (.leaf ⟨202, 255, 293, 330, 219886592852⟩)) (.leaf ⟨202, 255, 331, 427, 288647068603⟩)))

theorem join_1_13_s : Certified 1 13 false :=
  ⟨data_1_13_s, by decide +kernel⟩

private def data_1_14_s : Tree :=
(.splitStart 202 (.leaf ⟨78, 201, 257, 371, 228509045691⟩) (.splitEnd 332 (.splitEnd 294 (.splitStart 229 (.splitEnd 275 (.leaf ⟨202, 224, 257, 274, 219902255683⟩) (.leaf ⟨206, 228, 275, 293, 147141640891⟩)) (.splitEnd 277 (.splitStart 237 (.splitEnd 266 (.splitStart 233 (.leaf ⟨230, 230, 262, 262, 283770991139⟩) (.splitStart 234 (.leaf ⟨233, 233, 259, 259, 142293013282⟩) (.leaf ⟨234, 234, 260, 260, 283771220275⟩))) (.leaf ⟨231, 236, 266, 276, 77915558443⟩)) (.splitEnd 270 (.splitStart 247 (.splitEnd 267 (.leaf ⟨237, 237, 257, 257, 73569219347⟩) (.leaf ⟨245, 245, 267, 267, 73572422164⟩)) (.leaf ⟨247, 248, 263, 264, 73569276433⟩)) (.splitStart 244 (.leaf ⟨240, 241, 270, 271, 147137307922⟩) (.splitStart 252 (.leaf ⟨244, 244, 272, 272, 73320763685⟩) (.leaf ⟨252, 252, 276, 276, 146584768801⟩))))) (.splitStart 249 (.leaf ⟨229, 248, 277, 291, 147138491411⟩) (.leaf ⟨249, 255, 277, 293, 146635100706⟩)))) (.leaf ⟨202, 255, 294, 331, 288908002388⟩)) (.leaf ⟨202, 255, 332, 428, 223947242427⟩)))

theorem join_1_14_s : Certified 1 14 false :=
  ⟨data_1_14_s, by decide +kernel⟩

private def data_1_15_s : Tree :=
(.splitStart 202 (.leaf ⟨78, 201, 257, 379, 357627548603⟩) (.splitEnd 333 (.splitEnd 297 (.splitStart 228 (.splitEnd 277 (.leaf ⟨202, 227, 257, 276, 151182844452⟩) (.leaf ⟨203, 227, 277, 294, 146888936267⟩)) (.splitEnd 278 (.splitStart 238 (.splitEnd 262 (.splitStart 234 (.leaf ⟨233, 233, 259, 259, 142293013282⟩) (.splitStart 237 (.leaf ⟨234, 234, 260, 260, 283771220275⟩) (.leaf ⟨237, 237, 257, 257, 73569219347⟩))) (.splitEnd 275 (.leaf ⟨230, 236, 262, 266, 283771089713⟩) (.leaf ⟨233, 237, 275, 277, 146855301915⟩))) (.splitStart 246 (.splitEnd 271 (.splitEnd 270 (.leaf ⟨245, 245, 265, 265, 73303986708⟩) (.leaf ⟨244, 244, 270, 270, 142020452661⟩)) (.leaf ⟨238, 243, 271, 274, 146855301969⟩)) (.splitEnd 268 (.leaf ⟨247, 248, 263, 264, 73569276433⟩) (.splitStart 255 (.leaf ⟨246, 246, 268, 268, 73318666771⟩) (.leaf ⟨255, 255, 273, 273, 77612519699⟩))))) (.splitStart 245 (.leaf ⟨228, 244, 278, 296, 215338857813⟩) (.splitEnd 286 (.leaf ⟨247, 252, 278, 285, 215857898050⟩) (.leaf ⟨245, 255, 286, 295, 142307172884⟩))))) (.leaf ⟨202, 255, 297, 332, 155192537675⟩)) (.leaf ⟨202, 255, 333, 425, 228794809275⟩)))

theorem join_1_15_s : Certified 1 15 false :=
  ⟨data_1_15_s, by decide +kernel⟩

private def data_1_16_s : Tree :=
(.splitStart 202 (.leaf ⟨78, 201, 257, 373, 228509045691⟩) (.splitEnd 334 (.splitEnd 294 (.splitStart 229 (.splitEnd 274 (.splitStart 215 (.leaf ⟨202, 213, 257, 270, 219901207611⟩) (.leaf ⟨215, 228, 261, 273, 353046311476⟩)) (.leaf ⟨202, 227, 274, 293, 216176742987⟩)) (.splitEnd 275 (.splitStart 242 (.splitEnd 269 (.splitStart 234 (.leaf ⟨230, 233, 259, 262, 142292951842⟩) (.splitStart 237 (.leaf ⟨234, 234, 260, 260, 283771220275⟩) (.leaf ⟨237, 237, 257, 257, 73569219347⟩))) (.leaf ⟨229, 239, 269, 274, 210750288689⟩)) (.splitStart 250 (.splitStart 248 (.splitStart 247 (.leaf ⟨242, 242, 268, 268, 73300790033⟩) (.leaf ⟨247, 247, 263, 263, 73569276434⟩)) (.leaf ⟨248, 249, 264, 267, 73569214753⟩)) (.splitEnd 270 (.leaf ⟨250, 251, 266, 269, 73317552657⟩) (.leaf ⟨252, 254, 270, 272, 73300840721⟩)))) (.splitStart 240 (.leaf ⟨229, 238, 275, 293, 151180759851⟩) (.splitStart 247 (.leaf ⟨240, 244, 277, 285, 146618340133⟩) (.leaf ⟨247, 255, 281, 292, 215321092642⟩))))) (.leaf ⟨202, 255, 294, 333, 151434507323⟩)) (.leaf ⟨202, 255, 334, 431, 224233503675⟩)))

theorem join_1_16_s : Certified 1 16 false :=
  ⟨data_1_16_s, by decide +kernel⟩

theorem crossing (b : Fin 17) (different : (1 : Fin 17) ≠ b) : Certified 1 b false := by
  have hv : b.val ≠ 1 := fun eq => different (Fin.ext eq).symm
  have parts : b.val = 0 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 5 ∨ b.val = 6 ∨ b.val = 7 ∨ b.val = 8 ∨ b.val = 9 ∨ b.val = 10 ∨ b.val = 11 ∨ b.val = 12 ∨ b.val = 13 ∨ b.val = 14 ∨ b.val = 15 ∨ b.val = 16 := by omega
  rcases parts with h0 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16
  · have he : b = (0 : Fin 17) := Fin.ext h0
    subst b
    exact join_1_0_s
  · have he : b = (2 : Fin 17) := Fin.ext h2
    subst b
    exact join_1_2_s
  · have he : b = (3 : Fin 17) := Fin.ext h3
    subst b
    exact join_1_3_s
  · have he : b = (4 : Fin 17) := Fin.ext h4
    subst b
    exact join_1_4_s
  · have he : b = (5 : Fin 17) := Fin.ext h5
    subst b
    exact join_1_5_s
  · have he : b = (6 : Fin 17) := Fin.ext h6
    subst b
    exact join_1_6_s
  · have he : b = (7 : Fin 17) := Fin.ext h7
    subst b
    exact join_1_7_s
  · have he : b = (8 : Fin 17) := Fin.ext h8
    subst b
    exact join_1_8_s
  · have he : b = (9 : Fin 17) := Fin.ext h9
    subst b
    exact join_1_9_s
  · have he : b = (10 : Fin 17) := Fin.ext h10
    subst b
    exact join_1_10_s
  · have he : b = (11 : Fin 17) := Fin.ext h11
    subst b
    exact join_1_11_s
  · have he : b = (12 : Fin 17) := Fin.ext h12
    subst b
    exact join_1_12_s
  · have he : b = (13 : Fin 17) := Fin.ext h13
    subst b
    exact join_1_13_s
  · have he : b = (14 : Fin 17) := Fin.ext h14
    subst b
    exact join_1_14_s
  · have he : b = (15 : Fin 17) := Fin.ext h15
    subst b
    exact join_1_15_s
  · have he : b = (16 : Fin 17) := Fin.ext h16
    subst b
    exact join_1_16_s

theorem interior : Certified 1 (nextLetter 1) true := join_1_2_i
end Tangrams.Certificate.Row1
