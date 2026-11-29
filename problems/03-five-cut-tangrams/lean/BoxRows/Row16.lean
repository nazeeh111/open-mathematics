import BoxCheckData
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 65536
namespace Tangrams.Certificate.Row16
open Tangrams.Boxes

private def data_16_0_s : Tree :=
(.splitStart 201 (.leaf ⟨81, 200, 257, 370, 224215192763⟩) (.splitEnd 333 (.splitEnd 294 (.splitStart 230 (.leaf ⟨201, 229, 258, 293, 150897631795⟩) (.splitEnd 280 (.splitStart 241 (.splitEnd 262 (.splitStart 238 (.leaf ⟨235, 236, 258, 259, 73587168018⟩) (.splitStart 239 (.leaf ⟨238, 238, 260, 260, 73318674737⟩) (.leaf ⟨239, 239, 261, 261, 150628082451⟩))) (.leaf ⟨234, 240, 262, 275, 150879805746⟩)) (.splitStart 249 (.splitEnd 276 (.splitStart 248 (.leaf ⟨241, 241, 263, 263, 211026055697⟩) (.leaf ⟨248, 248, 266, 266, 142037160482⟩)) (.leaf ⟨243, 244, 276, 277, 215036990011⟩)) (.splitStart 251 (.splitStart 250 (.residual 249 18) (.residual 250 18)) (.splitStart 255 (.leaf ⟨251, 251, 269, 269, 215035814162⟩) (.leaf ⟨255, 255, 271, 271, 81890709794⟩))))) (.leaf ⟨230, 254, 280, 293, 146618397490⟩))) (.leaf ⟨201, 255, 294, 332, 219633953603⟩)) (.leaf ⟨201, 255, 333, 429, 765080615867⟩)))

theorem join_16_0_s : Certified 16 0 false :=
  ⟨data_16_0_s, by decide +kernel⟩

private def data_16_0_i : Tree :=
(.splitEnd 176 (.splitEnd 124 (.splitStart 32 (.splitEnd 79 (.splitEnd 52 (.splitEnd 36 (.splitStart 5 (.splitEnd 24 (.splitEnd 19 (.leaf ⟨4, 4, 18, 18, 73300775201⟩) (.splitEnd 23 (.leaf ⟨3, 3, 19, 19, 73317552418⟩) (.leaf ⟨1, 1, 23, 23, 215036801585⟩))) (.splitEnd 26 (.leaf ⟨0, 0, 24, 24, 215068386065⟩) (.leaf ⟨2, 4, 26, 34, 82444489505⟩))) (.splitStart 8 (.leaf ⟨5, 7, 31, 33, 142322307859⟩) (.splitStart 15 (.leaf ⟨8, 8, 30, 30, 142322307858⟩) (.leaf ⟨15, 18, 34, 35, 142021370145⟩)))) (.splitStart 17 (.splitEnd 44 (.leaf ⟨3, 16, 36, 42, 146333110834⟩) (.leaf ⟨2, 11, 44, 51, 150913294891⟩)) (.splitStart 25 (.splitEnd 38 (.leaf ⟨19, 19, 37, 37, 142289805842⟩) (.leaf ⟨17, 20, 38, 43, 146584773137⟩)) (.splitEnd 45 (.splitEnd 44 (.residual 25 16) (.leaf ⟨26, 26, 44, 44, 73588085265⟩)) (.leaf ⟨27, 28, 45, 46, 77596864786⟩))))) (.splitStart 16 (.leaf ⟨2, 15, 52, 76, 215337804587⟩) (.splitEnd 62 (.splitStart 25 (.leaf ⟨16, 21, 55, 60, 82445541947⟩) (.splitEnd 53 (.leaf ⟨30, 30, 52, 52, 73317556786⟩) (.leaf ⟨25, 29, 53, 59, 219599217203⟩))) (.leaf ⟨18, 28, 62, 78, 185525740067⟩)))) (.leaf ⟨0, 31, 79, 123, 155478831915⟩)) (.splitStart 56 (.splitEnd 89 (.splitEnd 71 (.splitEnd 61 (.splitEnd 58 (.splitEnd 56 (.leaf ⟨33, 33, 49, 49, 73301824034⟩) (.leaf ⟨38, 39, 56, 57, 73300775185⟩)) (.leaf ⟨40, 42, 58, 60, 73837646097⟩)) (.splitStart 37 (.leaf ⟨34, 36, 61, 66, 356785398801⟩) (.splitStart 45 (.splitStart 44 (.leaf ⟨37, 37, 67, 67, 157590557249⟩) (.leaf ⟨44, 44, 68, 68, 159204446737⟩)) (.splitStart 46 (.residual 45 24) (.residual 46 24))))) (.splitStart 43 (.leaf ⟨32, 38, 74, 87, 150939439908⟩) (.splitEnd 83 (.splitStart 50 (.residual 47 24) (.splitStart 51 (.residual 50 22) (.residual 51 22))) (.leaf ⟨43, 49, 83, 88, 146585825867⟩)))) (.leaf ⟨32, 55, 89, 121, 146603651643⟩)) (.splitStart 74 (.splitEnd 95 (.splitEnd 88 (.splitEnd 79 (.splitStart 62 (.leaf ⟨61, 61, 75, 75, 142020256018⟩) (.leaf ⟨62, 63, 76, 77, 77595742737⟩)) (.splitStart 65 (.leaf ⟨56, 56, 86, 86, 142575014211⟩) (.splitEnd 87 (.leaf ⟨65, 65, 79, 79, 77612585233⟩) (.leaf ⟨67, 67, 87, 87, 150896579089⟩)))) (.splitStart 62 (.leaf ⟨59, 61, 89, 91, 146610917922⟩) (.splitStart 64 (.leaf ⟨62, 63, 92, 93, 146602135842⟩) (.splitEnd 94 (.residual 68 20) (.leaf ⟨64, 64, 94, 94, 279745536689⟩))))) (.splitEnd 110 (.splitStart 65 (.leaf ⟨57, 60, 99, 106, 146752545083⟩) (.leaf ⟨65, 73, 95, 109, 78150574626⟩)) (.leaf ⟨56, 70, 110, 123, 146602664507⟩))) (.splitStart 85 (.splitEnd 107 (.splitEnd 98 (.splitStart 76 (.residual 75 16) (.splitStart 77 (.leaf ⟨76, 76, 92, 92, 73570259489⟩) (.residual 77 16))) (.splitStart 80 (.leaf ⟨74, 79, 98, 103, 142305530402⟩) (.leaf ⟨80, 81, 104, 105, 146584769074⟩))) (.splitEnd 118 (.leaf ⟨74, 84, 107, 116, 215320961826⟩) (.leaf ⟨76, 83, 118, 123, 142307631659⟩))) (.splitStart 92 (.splitEnd 110 (.splitStart 88 (.leaf ⟨87, 87, 109, 109, 77882073378⟩) (.splitStart 90 (.leaf ⟨88, 88, 108, 108, 77882073362⟩) (.leaf ⟨90, 90, 106, 106, 78133727505⟩))) (.leaf ⟨85, 89, 110, 121, 146869985810⟩)) (.splitStart 103 (.leaf ⟨92, 98, 115, 118, 73570325026⟩) (.splitStart 107 (.leaf ⟨103, 104, 122, 123, 77612519697⟩) (.leaf ⟨107, 108, 119, 120, 73300775185⟩)))))))) (.splitStart 67 (.leaf ⟨1, 66, 124, 175, 215589604283⟩) (.splitStart 102 (.splitEnd 149 (.splitStart 86 (.leaf ⟨67, 85, 125, 146, 150896583211⟩) (.splitEnd 135 (.leaf ⟨86, 98, 125, 134, 215069369122⟩) (.leaf ⟨87, 100, 135, 147, 217737994802⟩))) (.leaf ⟨70, 101, 149, 175, 155477881787⟩)) (.splitStart 123 (.splitEnd 149 (.splitStart 113 (.splitEnd 142 (.leaf ⟨102, 111, 132, 134, 146618327315⟩) (.leaf ⟨108, 112, 142, 146, 150897566227⟩)) (.splitEnd 140 (.splitEnd 130 (.leaf ⟨117, 117, 129, 129, 73300775185⟩) (.splitEnd 137 (.leaf ⟨116, 116, 130, 130, 77595742482⟩) (.leaf ⟨115, 115, 137, 137, 146333049377⟩))) (.splitStart 120 (.leaf ⟨113, 114, 140, 141, 154922983970⟩) (.leaf ⟨120, 121, 146, 147, 219330908466⟩)))) (.leaf ⟨102, 121, 149, 175, 146619511332⟩)) (.splitStart 135 (.splitEnd 161 (.splitEnd 151 (.splitStart 124 (.leaf ⟨123, 123, 149, 149, 142591803667⟩) (.splitStart 132 (.leaf ⟨124, 124, 148, 148, 73319719955⟩) (.residual 132 18))) (.splitEnd 157 (.splitStart 133 (.leaf ⟨128, 128, 152, 152, 146333180452⟩) (.leaf ⟨133, 133, 151, 151, 142289736210⟩)) (.leaf ⟨127, 129, 157, 159, 142021370155⟩))) (.leaf ⟨123, 132, 161, 170, 283772130100⟩)) (.splitEnd 163 (.splitStart 140 (.splitStart 138 (.leaf ⟨137, 137, 155, 155, 73318670625⟩) (.splitStart 139 (.leaf ⟨138, 138, 154, 154, 73318670609⟩) (.leaf ⟨139, 139, 153, 153, 73317556753⟩))) (.splitStart 149 (.splitStart 144 (.leaf ⟨140, 140, 156, 156, 77595812385⟩) (.leaf ⟨144, 144, 160, 160, 142288687393⟩)) (.leaf ⟨149, 150, 161, 162, 73300775185⟩))) (.splitStart 147 (.leaf ⟨135, 142, 163, 174, 146601484849⟩) (.splitEnd 171 (.splitEnd 170 (.leaf ⟨148, 148, 164, 164, 77595742482⟩) (.leaf ⟨152, 152, 170, 170, 77595808017⟩)) (.splitStart 153 (.leaf ⟨147, 147, 175, 175, 146584707611⟩) (.leaf ⟨153, 153, 171, 171, 73317556753⟩)))))))))) (.splitStart 119 (.leaf ⟨2, 118, 176, 256, 219922318011⟩) (.splitStart 161 (.splitEnd 214 (.splitStart 140 (.leaf ⟨119, 138, 176, 213, 146869989947⟩) (.splitEnd 195 (.splitStart 148 (.leaf ⟨140, 146, 176, 194, 150895469122⟩) (.splitStart 157 (.leaf ⟨148, 156, 178, 183, 146584707602⟩) (.leaf ⟨157, 160, 179, 188, 146601480481⟩))) (.leaf ⟨140, 160, 195, 213, 215337804843⟩))) (.leaf ⟨119, 160, 214, 256, 224235008827⟩)) (.splitEnd 232 (.splitStart 181 (.splitEnd 205 (.splitEnd 196 (.splitStart 165 (.splitEnd 183 (.leaf ⟨164, 164, 182, 182, 146316333329⟩) (.leaf ⟨161, 163, 183, 191, 146601550354⟩)) (.splitStart 174 (.leaf ⟨165, 165, 189, 189, 146601550369⟩) (.splitStart 176 (.leaf ⟨174, 174, 192, 192, 73569215010⟩) (.leaf ⟨176, 176, 194, 194, 77613568290⟩)))) (.splitStart 169 (.leaf ⟨161, 168, 201, 204, 223909913131⟩) (.splitStart 173 (.leaf ⟨169, 172, 198, 203, 77614686754⟩) (.splitStart 180 (.leaf ⟨173, 173, 199, 199, 77614686753⟩) (.leaf ⟨180, 180, 196, 196, 142288691473⟩))))) (.splitEnd 219 (.splitStart 177 (.leaf ⟨167, 176, 205, 216, 220421300771⟩) (.leaf ⟨177, 180, 208, 217, 151215285009⟩)) (.leaf ⟨161, 177, 219, 231, 219617254178⟩))) (.splitStart 190 (.splitEnd 219 (.splitEnd 211 (.splitEnd 200 (.leaf ⟨181, 181, 195, 195, 77612519953⟩) (.splitStart 184 (.residual 183 18) (.leaf ⟨184, 184, 200, 200, 73334395153⟩))) (.leaf ⟨186, 188, 211, 218, 73335579682⟩)) (.splitEnd 226 (.splitStart 184 (.leaf ⟨183, 183, 225, 225, 559170135355⟩) (.splitStart 189 (.leaf ⟨184, 184, 224, 224, 559170135099⟩) (.leaf ⟨189, 189, 219, 219, 150610322756⟩))) (.leaf ⟨181, 186, 226, 229, 172387086939⟩))) (.splitStart 200 (.splitEnd 216 (.splitStart 196 (.leaf ⟨193, 193, 215, 215, 210741899540⟩) (.splitStart 197 (.leaf ⟨196, 196, 214, 214, 73301897489⟩) (.residual 197 16))) (.splitEnd 227 (.splitStart 194 (.leaf ⟨190, 190, 220, 220, 150610322740⟩) (.leaf ⟨194, 194, 216, 216, 210741899539⟩)) (.leaf ⟨194, 195, 227, 230, 352776696387⟩))) (.splitStart 207 (.splitStart 201 (.leaf ⟨200, 200, 224, 224, 73839743299⟩) (.splitStart 205 (.leaf ⟨201, 201, 225, 225, 77866275123⟩) (.leaf ⟨205, 205, 223, 223, 73318666514⟩))) (.splitStart 216 (.splitEnd 228 (.leaf ⟨207, 207, 221, 221, 73569214737⟩) (.leaf ⟨212, 212, 228, 228, 73570259490⟩)) (.splitStart 217 (.leaf ⟨216, 216, 230, 230, 73317552402⟩) (.leaf ⟨217, 217, 231, 231, 142038077713⟩))))))) (.splitStart 199 (.splitStart 178 (.leaf ⟨161, 177, 233, 253, 151191303099⟩) (.leaf ⟨178, 198, 232, 256, 146702275876⟩)) (.splitStart 215 (.splitEnd 242 (.splitStart 205 (.leaf ⟨199, 203, 235, 237, 215321153851⟩) (.leaf ⟨205, 211, 232, 241, 142306513443⟩)) (.leaf ⟨200, 214, 242, 256, 146618328099⟩)) (.splitStart 223 (.leaf ⟨215, 222, 244, 255, 211026059810⟩) (.splitEnd 251 (.splitEnd 249 (.splitEnd 248 (.leaf ⟨223, 223, 239, 239, 73569276178⟩) (.leaf ⟨226, 226, 248, 248, 215051542801⟩)) (.leaf ⟨224, 225, 249, 250, 150879674914⟩)) (.leaf ⟨229, 232, 251, 254, 73602900258⟩)))))))))

theorem join_16_0_i : Certified 16 0 true :=
  ⟨data_16_0_i, by decide +kernel⟩

private def data_16_1_s : Tree :=
(.splitStart 204 (.leaf ⟨81, 203, 257, 382, 435222296123⟩) (.splitEnd 332 (.splitEnd 295 (.splitStart 231 (.leaf ⟨204, 230, 260, 294, 150899798579⟩) (.splitEnd 274 (.splitStart 243 (.splitStart 238 (.splitEnd 266 (.leaf ⟨235, 236, 258, 259, 73587168018⟩) (.leaf ⟨231, 232, 266, 267, 215321027131⟩)) (.splitStart 240 (.splitStart 239 (.leaf ⟨238, 238, 260, 260, 73318674737⟩) (.leaf ⟨239, 239, 261, 261, 150628082451⟩)) (.leaf ⟨240, 241, 262, 263, 211026055697⟩))) (.splitStart 247 (.leaf ⟨243, 246, 265, 270, 73588089378⟩) (.splitStart 253 (.leaf ⟨247, 248, 271, 272, 73317683746⟩) (.leaf ⟨253, 254, 266, 267, 73300775185⟩)))) (.splitStart 243 (.leaf ⟨231, 242, 276, 293, 284292166321⟩) (.splitEnd 283 (.leaf ⟨251, 255, 274, 281, 81924334097⟩) (.leaf ⟨243, 250, 283, 294, 350864159010⟩))))) (.leaf ⟨204, 255, 295, 331, 217771619379⟩)) (.leaf ⟨204, 255, 332, 431, 361644669883⟩)))

theorem join_16_1_s : Certified 16 1 false :=
  ⟨data_16_1_s, by decide +kernel⟩

private def data_16_2_s : Tree :=
(.splitStart 202 (.leaf ⟨81, 201, 257, 375, 224465802171⟩) (.splitEnd 335 (.splitEnd 295 (.splitStart 228 (.leaf ⟨202, 227, 258, 294, 215338852915⟩) (.splitEnd 275 (.splitEnd 266 (.splitStart 239 (.leaf ⟨235, 238, 258, 260, 142038151473⟩) (.splitStart 241 (.leaf ⟨239, 240, 261, 262, 150628082450⟩) (.leaf ⟨241, 243, 263, 265, 78133731858⟩))) (.splitStart 247 (.splitStart 244 (.leaf ⟨237, 237, 267, 267, 142576001579⟩) (.leaf ⟨244, 246, 266, 272, 142306583074⟩)) (.splitEnd 271 (.leaf ⟨248, 249, 269, 270, 146316276003⟩) (.leaf ⟨247, 250, 271, 274, 146584773154⟩)))) (.splitStart 238 (.leaf ⟨228, 237, 275, 291, 146618393387⟩) (.splitEnd 287 (.splitStart 251 (.leaf ⟨238, 245, 284, 285, 151164953419⟩) (.leaf ⟨251, 252, 275, 276, 146600501794⟩)) (.leaf ⟨242, 255, 287, 294, 116553560611⟩))))) (.leaf ⟨202, 253, 295, 334, 215624135227⟩)) (.leaf ⟨202, 255, 335, 431, 288655915963⟩)))

theorem join_16_2_s : Certified 16 2 false :=
  ⟨data_16_2_s, by decide +kernel⟩

private def data_16_3_s : Tree :=
(.splitEnd 311 (.splitStart 178 (.leaf ⟨81, 177, 257, 310, 151191796667⟩) (.splitStart 218 (.leaf ⟨178, 217, 257, 310, 219917984555⟩) (.splitEnd 284 (.splitStart 238 (.splitEnd 270 (.splitStart 222 (.leaf ⟨218, 221, 264, 267, 150896518075⟩) (.splitStart 235 (.leaf ⟨222, 223, 261, 266, 146602603051⟩) (.leaf ⟨235, 236, 258, 259, 73587168018⟩))) (.leaf ⟨220, 237, 270, 281, 155191550507⟩)) (.splitEnd 270 (.splitStart 245 (.splitStart 240 (.splitStart 239 (.leaf ⟨238, 238, 260, 260, 73318674737⟩) (.leaf ⟨239, 239, 261, 261, 150628082451⟩)) (.leaf ⟨240, 241, 262, 263, 211026055697⟩)) (.splitStart 247 (.leaf ⟨245, 246, 266, 267, 77614621218⟩) (.splitStart 255 (.leaf ⟨247, 247, 265, 265, 73571312161⟩) (.leaf ⟨255, 255, 269, 269, 77612519697⟩)))) (.splitStart 244 (.leaf ⟨238, 243, 271, 283, 284041552419⟩) (.splitStart 249 (.leaf ⟨244, 248, 272, 274, 146333119010⟩) (.splitEnd 276 (.leaf ⟨254, 254, 270, 270, 142288687377⟩) (.leaf ⟨249, 250, 276, 277, 146584773410⟩)))))) (.splitStart 235 (.leaf ⟨218, 234, 284, 310, 146872083387⟩) (.leaf ⟨235, 255, 286, 308, 357056004899⟩))))) (.leaf ⟨132, 255, 311, 435, 225004729435⟩))

theorem join_16_3_s : Certified 16 3 false :=
  ⟨data_16_3_s, by decide +kernel⟩

private def data_16_4_s : Tree :=
(.splitStart 202 (.leaf ⟨81, 201, 257, 374, 224751014843⟩) (.splitEnd 330 (.splitEnd 293 (.splitStart 229 (.leaf ⟨202, 228, 258, 292, 215355629874⟩) (.splitEnd 272 (.splitStart 241 (.splitEnd 261 (.leaf ⟨235, 238, 258, 260, 142038151473⟩) (.splitEnd 270 (.leaf ⟨239, 240, 261, 262, 150628082450⟩) (.leaf ⟨231, 232, 270, 271, 215321026891⟩))) (.splitStart 246 (.splitEnd 268 (.splitStart 245 (.leaf ⟨241, 241, 263, 263, 211026055697⟩) (.leaf ⟨245, 245, 267, 267, 142322311713⟩)) (.leaf ⟨243, 244, 268, 269, 142322311699⟩)) (.splitStart 253 (.leaf ⟨246, 247, 265, 266, 77614621217⟩) (.leaf ⟨253, 254, 270, 271, 150626963745⟩)))) (.splitStart 244 (.splitEnd 282 (.leaf ⟨229, 242, 272, 281, 232501944853⟩) (.leaf ⟨234, 238, 282, 290, 155610919483⟩)) (.splitEnd 283 (.splitEnd 276 (.splitStart 252 (.leaf ⟨248, 248, 274, 274, 150628086306⟩) (.leaf ⟨252, 252, 272, 272, 150628012562⟩)) (.leaf ⟨250, 251, 276, 277, 288368956193⟩)) (.splitStart 249 (.leaf ⟨244, 245, 291, 292, 146870191035⟩) (.splitStart 255 (.leaf ⟨249, 249, 287, 287, 81911887387⟩) (.leaf ⟨255, 255, 283, 283, 78973899282⟩))))))) (.leaf ⟨202, 255, 293, 329, 155731637811⟩)) (.leaf ⟨202, 255, 330, 425, 220172368827⟩)))

theorem join_16_4_s : Certified 16 4 false :=
  ⟨data_16_4_s, by decide +kernel⟩

private def data_16_5_s : Tree :=
(.splitStart 200 (.leaf ⟨81, 199, 257, 373, 220456113595⟩) (.splitEnd 331 (.splitEnd 295 (.splitStart 227 (.leaf ⟨200, 226, 258, 294, 288354411571⟩) (.splitEnd 277 (.splitStart 240 (.splitEnd 267 (.splitStart 238 (.leaf ⟨235, 236, 258, 259, 73587168018⟩) (.splitStart 239 (.leaf ⟨238, 238, 260, 260, 73318674737⟩) (.leaf ⟨239, 239, 261, 261, 150628082451⟩))) (.leaf ⟨227, 237, 267, 276, 146601550883⟩)) (.splitStart 248 (.leaf ⟨240, 243, 262, 266, 78133731858⟩) (.splitStart 252 (.leaf ⟨248, 249, 269, 272, 73301831971⟩) (.leaf ⟨252, 255, 275, 276, 146583724321⟩)))) (.splitStart 244 (.leaf ⟨231, 243, 277, 287, 215336821291⟩) (.splitEnd 290 (.leaf ⟨244, 254, 277, 289, 146618327601⟩) (.leaf ⟨246, 250, 290, 294, 146619380283⟩))))) (.leaf ⟨200, 255, 295, 330, 353179480867⟩)) (.leaf ⟨200, 255, 331, 431, 292899503035⟩)))

theorem join_16_5_s : Certified 16 5 false :=
  ⟨data_16_5_s, by decide +kernel⟩

private def data_16_6_s : Tree :=
(.splitEnd 307 (.splitStart 179 (.leaf ⟨81, 178, 257, 306, 357610273723⟩) (.splitStart 214 (.leaf ⟨179, 213, 257, 306, 293184156235⟩) (.splitEnd 283 (.splitStart 236 (.splitEnd 272 (.leaf ⟨215, 235, 259, 271, 215319982882⟩) (.leaf ⟨225, 234, 272, 282, 288336524331⟩)) (.splitEnd 269 (.splitStart 240 (.splitEnd 261 (.leaf ⟨236, 238, 258, 260, 142038151473⟩) (.leaf ⟨237, 239, 261, 267, 150628082211⟩)) (.splitStart 244 (.leaf ⟨240, 241, 262, 263, 211026055697⟩) (.leaf ⟨244, 247, 265, 268, 73319653921⟩))) (.splitStart 248 (.splitEnd 279 (.leaf ⟨236, 243, 269, 274, 78150508883⟩) (.leaf ⟨241, 242, 279, 280, 292897829147⟩)) (.splitEnd 275 (.splitStart 255 (.leaf ⟨254, 254, 270, 270, 73585988113⟩) (.residual 255 16)) (.splitEnd 276 (.leaf ⟨249, 249, 275, 275, 77880959515⟩) (.splitStart 254 (.leaf ⟨248, 248, 276, 276, 77865357843⟩) (.leaf ⟨254, 254, 282, 282, 142558178081⟩))))))) (.splitStart 234 (.leaf ⟨214, 231, 284, 304, 147289416891⟩) (.splitEnd 293 (.splitStart 251 (.leaf ⟨234, 250, 283, 292, 155747295780⟩) (.leaf ⟨251, 255, 285, 289, 219633885730⟩)) (.leaf ⟨234, 249, 293, 306, 296927638587⟩)))))) (.leaf ⟨136, 255, 307, 433, 361653098059⟩))

theorem join_16_6_s : Certified 16 6 false :=
  ⟨data_16_6_s, by decide +kernel⟩

private def data_16_7_s : Tree :=
(.splitEnd 309 (.splitStart 177 (.leaf ⟨81, 176, 257, 308, 153331940283⟩) (.splitStart 216 (.leaf ⟨177, 215, 257, 308, 219935814459⟩) (.splitEnd 285 (.splitStart 236 (.splitEnd 272 (.leaf ⟨218, 235, 259, 268, 146601550626⟩) (.leaf ⟨216, 235, 272, 284, 146619441739⟩)) (.splitEnd 271 (.splitStart 241 (.splitStart 239 (.leaf ⟨236, 238, 258, 260, 142038151473⟩) (.leaf ⟨239, 240, 261, 262, 150628082450⟩)) (.splitStart 248 (.splitStart 247 (.leaf ⟨241, 241, 263, 263, 211026055697⟩) (.leaf ⟨247, 247, 265, 265, 73571312161⟩)) (.leaf ⟨248, 249, 266, 267, 73301831971⟩))) (.splitStart 244 (.leaf ⟨236, 243, 274, 280, 146869985859⟩) (.splitEnd 276 (.leaf ⟨254, 255, 271, 272, 77612520209⟩) (.leaf ⟨244, 252, 276, 284, 210758672930⟩))))) (.splitStart 237 (.leaf ⟨216, 236, 285, 308, 151216337595⟩) (.leaf ⟨237, 254, 285, 308, 146921370146⟩))))) (.leaf ⟨133, 255, 309, 432, 228777542843⟩))

theorem join_16_7_s : Certified 16 7 false :=
  ⟨data_16_7_s, by decide +kernel⟩

private def data_16_8_s : Tree :=
(.splitStart 202 (.leaf ⟨81, 201, 257, 378, 224465802171⟩) (.splitEnd 335 (.splitEnd 296 (.splitStart 228 (.leaf ⟨202, 227, 258, 295, 159521055027⟩) (.splitEnd 277 (.splitStart 241 (.splitEnd 261 (.leaf ⟨235, 238, 258, 260, 142038151473⟩) (.splitEnd 267 (.leaf ⟨239, 240, 261, 262, 150628082450⟩) (.leaf ⟨234, 237, 267, 276, 146635104818⟩))) (.splitStart 248 (.leaf ⟨241, 244, 263, 268, 78133731857⟩) (.splitStart 250 (.leaf ⟨248, 249, 270, 271, 142021308707⟩) (.splitStart 255 (.leaf ⟨250, 250, 272, 272, 142021304596⟩) (.leaf ⟨255, 255, 275, 275, 146585755937⟩))))) (.splitStart 240 (.leaf ⟨228, 239, 277, 291, 147156247115⟩) (.splitEnd 286 (.leaf ⟨241, 253, 277, 285, 146618393138⟩) (.leaf ⟨240, 246, 286, 293, 215322145323⟩))))) (.leaf ⟨202, 255, 296, 334, 215876778787⟩)) (.leaf ⟨202, 255, 335, 425, 430375156667⟩)))

theorem join_16_8_s : Certified 16 8 false :=
  ⟨data_16_8_s, by decide +kernel⟩

private def data_16_9_s : Tree :=
(.splitStart 204 (.leaf ⟨81, 203, 257, 376, 288675411515⟩) (.splitEnd 338 (.splitEnd 299 (.splitStart 233 (.splitEnd 274 (.leaf ⟨204, 232, 260, 273, 215321104930⟩) (.leaf ⟨204, 232, 274, 292, 228492194619⟩)) (.splitEnd 278 (.splitStart 243 (.splitEnd 261 (.leaf ⟨235, 238, 258, 260, 142038151473⟩) (.splitEnd 263 (.leaf ⟨239, 240, 261, 262, 150628082450⟩) (.splitEnd 271 (.leaf ⟨241, 241, 263, 263, 211026055697⟩) (.leaf ⟨237, 237, 271, 271, 142576001579⟩)))) (.splitStart 249 (.splitEnd 269 (.leaf ⟨243, 246, 265, 268, 73588089378⟩) (.leaf ⟨244, 247, 269, 270, 142576001569⟩)) (.splitEnd 273 (.leaf ⟨253, 254, 266, 267, 73300775185⟩) (.leaf ⟨249, 250, 273, 274, 146601484834⟩)))) (.splitStart 242 (.leaf ⟨233, 240, 282, 298, 159774880811⟩) (.splitStart 248 (.leaf ⟨242, 247, 286, 291, 147424784931⟩) (.splitStart 254 (.leaf ⟨248, 251, 278, 281, 146651886113⟩) (.leaf ⟨254, 255, 283, 284, 159470924081⟩)))))) (.leaf ⟨204, 255, 299, 337, 228223832923⟩)) (.leaf ⟨204, 255, 338, 430, 219911273403⟩)))

theorem join_16_9_s : Certified 16 9 false :=
  ⟨data_16_9_s, by decide +kernel⟩

private def data_16_10_s : Tree :=
(.splitStart 205 (.leaf ⟨81, 204, 257, 382, 151468066235⟩) (.splitEnd 332 (.splitEnd 297 (.splitStart 231 (.leaf ⟨205, 230, 260, 294, 220153979427⟩) (.splitEnd 277 (.splitEnd 266 (.splitStart 239 (.leaf ⟨235, 238, 258, 260, 142038151473⟩) (.splitStart 241 (.leaf ⟨239, 240, 261, 262, 150628082450⟩) (.leaf ⟨241, 243, 263, 265, 78133731858⟩))) (.splitStart 248 (.splitStart 244 (.leaf ⟨237, 242, 274, 275, 150895534891⟩) (.leaf ⟨244, 247, 266, 267, 73588089377⟩)) (.leaf ⟨248, 251, 268, 271, 142021308705⟩))) (.splitStart 244 (.leaf ⟨231, 242, 277, 295, 146870055723⟩) (.leaf ⟨244, 255, 278, 289, 142323356211⟩)))) (.leaf ⟨205, 255, 297, 331, 224181564235⟩)) (.leaf ⟨205, 255, 332, 426, 301508311995⟩)))

theorem join_16_10_s : Certified 16 10 false :=
  ⟨data_16_10_s, by decide +kernel⟩

private def data_16_11_s : Tree :=
(.splitStart 204 (.leaf ⟨81, 203, 257, 377, 361905861963⟩) (.splitEnd 332 (.splitEnd 296 (.splitStart 231 (.leaf ⟨204, 229, 260, 295, 288873456419⟩) (.splitEnd 275 (.splitStart 241 (.splitEnd 261 (.leaf ⟨235, 238, 258, 260, 142038151473⟩) (.splitEnd 273 (.leaf ⟨239, 240, 261, 262, 150628082450⟩) (.leaf ⟨231, 232, 273, 274, 146602599099⟩))) (.splitStart 249 (.splitEnd 271 (.splitStart 247 (.leaf ⟨241, 241, 263, 263, 211026055697⟩) (.leaf ⟨247, 247, 265, 265, 73571312161⟩)) (.leaf ⟨245, 246, 271, 272, 215035880226⟩)) (.splitEnd 273 (.splitStart 250 (.residual 249 18) (.leaf ⟨250, 250, 268, 268, 210740781587⟩)) (.splitStart 254 (.leaf ⟨253, 253, 273, 273, 142306644498⟩) (.leaf ⟨254, 254, 274, 274, 210757628194⟩))))) (.splitStart 241 (.leaf ⟨233, 240, 275, 290, 215337939499⟩) (.splitEnd 291 (.splitStart 244 (.leaf ⟨241, 242, 283, 284, 144739279659⟩) (.leaf ⟨244, 255, 277, 280, 142306648611⟩)) (.leaf ⟨247, 251, 291, 295, 215069434299⟩))))) (.leaf ⟨205, 255, 296, 331, 296943367235⟩)) (.leaf ⟨204, 255, 332, 429, 357628099515⟩)))

theorem join_16_11_s : Certified 16 11 false :=
  ⟨data_16_11_s, by decide +kernel⟩

private def data_16_12_s : Tree :=
(.splitStart 203 (.leaf ⟨81, 202, 257, 382, 219919168955⟩) (.splitEnd 333 (.splitEnd 294 (.splitStart 230 (.leaf ⟨203, 229, 260, 293, 219349721635⟩) (.splitEnd 273 (.splitStart 241 (.splitEnd 262 (.splitStart 238 (.leaf ⟨235, 236, 258, 259, 73587168018⟩) (.splitStart 239 (.leaf ⟨238, 238, 260, 260, 73318674737⟩) (.leaf ⟨239, 239, 261, 261, 150628082451⟩))) (.leaf ⟨231, 240, 262, 272, 146601550370⟩)) (.splitStart 246 (.leaf ⟨241, 244, 263, 268, 78133731857⟩) (.splitStart 253 (.leaf ⟨246, 247, 269, 270, 73319653921⟩) (.leaf ⟨253, 254, 271, 272, 77595742497⟩)))) (.splitStart 241 (.leaf ⟨230, 240, 273, 293, 150897635627⟩) (.splitEnd 285 (.splitStart 252 (.leaf ⟨248, 251, 280, 283, 215330398738⟩) (.leaf ⟨252, 255, 277, 282, 146868937250⟩)) (.leaf ⟨241, 253, 285, 293, 215338914609⟩))))) (.splitStart 231 (.leaf ⟨203, 230, 294, 332, 362190941115⟩) (.leaf ⟨231, 255, 294, 332, 361903764275⟩))) (.leaf ⟨203, 255, 333, 431, 215347870651⟩)))

theorem join_16_12_s : Certified 16 12 false :=
  ⟨data_16_12_s, by decide +kernel⟩

private def data_16_13_s : Tree :=
(.splitStart 203 (.leaf ⟨81, 202, 257, 375, 219919111355⟩) (.splitEnd 336 (.splitEnd 296 (.splitStart 230 (.leaf ⟨203, 229, 260, 295, 215589597763⟩) (.splitEnd 278 (.splitStart 241 (.splitEnd 261 (.leaf ⟨235, 238, 258, 260, 142038151473⟩) (.splitEnd 268 (.leaf ⟨239, 240, 261, 262, 150628082450⟩) (.leaf ⟨230, 234, 268, 276, 215321027099⟩))) (.splitStart 250 (.splitEnd 266 (.leaf ⟨241, 243, 263, 265, 78133731858⟩) (.splitStart 249 (.leaf ⟨242, 242, 266, 266, 150628081953⟩) (.leaf ⟨249, 249, 273, 273, 146584707619⟩))) (.splitEnd 275 (.splitStart 255 (.leaf ⟨250, 250, 274, 274, 146333049378⟩) (.leaf ⟨255, 255, 269, 269, 73569210641⟩)) (.leaf ⟨251, 252, 275, 276, 146584769058⟩)))) (.splitStart 243 (.leaf ⟨231, 242, 280, 295, 159502377499⟩) (.splitEnd 291 (.splitEnd 285 (.leaf ⟨248, 254, 278, 284, 146871099682⟩) (.leaf ⟨245, 255, 285, 289, 146618396963⟩)) (.leaf ⟨243, 253, 291, 295, 219902325307⟩))))) (.leaf ⟨203, 254, 296, 334, 288622850995⟩)) (.leaf ⟨203, 255, 336, 428, 151460232123⟩)))

theorem join_16_13_s : Certified 16 13 false :=
  ⟨data_16_13_s, by decide +kernel⟩

private def data_16_14_s : Tree :=
(.splitEnd 310 (.splitStart 177 (.leaf ⟨81, 176, 257, 309, 185544195003⟩) (.splitStart 218 (.leaf ⟨177, 217, 257, 309, 219901268779⟩) (.splitEnd 284 (.splitStart 238 (.splitEnd 272 (.splitStart 222 (.leaf ⟨218, 221, 264, 269, 150896518075⟩) (.splitStart 235 (.leaf ⟨222, 223, 261, 268, 146602603051⟩) (.leaf ⟨235, 236, 258, 259, 73587168018⟩))) (.leaf ⟨224, 234, 272, 282, 146618331691⟩)) (.splitEnd 269 (.splitStart 243 (.splitStart 240 (.splitStart 239 (.leaf ⟨238, 238, 260, 260, 73318674737⟩) (.leaf ⟨239, 239, 261, 261, 150628082451⟩)) (.leaf ⟨240, 241, 262, 263, 211026055697⟩)) (.leaf ⟨243, 247, 265, 268, 73588089377⟩)) (.splitEnd 275 (.splitStart 249 (.leaf ⟨245, 248, 269, 272, 142038209058⟩) (.leaf ⟨249, 250, 273, 274, 146584711458⟩)) (.splitStart 252 (.leaf ⟨242, 251, 275, 278, 146601550369⟩) (.leaf ⟨252, 255, 282, 283, 146618323490⟩))))) (.leaf ⟨218, 254, 284, 309, 151183827491⟩)))) (.leaf ⟨132, 255, 310, 435, 224483620283⟩))

theorem join_16_14_s : Certified 16 14 false :=
  ⟨data_16_14_s, by decide +kernel⟩

private def data_16_15_s : Tree :=
(.splitStart 202 (.leaf ⟨81, 201, 257, 379, 224465802171⟩) (.splitEnd 334 (.splitEnd 295 (.splitStart 226 (.leaf ⟨202, 225, 258, 294, 215355630132⟩) (.splitEnd 278 (.splitStart 238 (.splitEnd 271 (.splitEnd 267 (.leaf ⟨235, 236, 258, 259, 73587168018⟩) (.leaf ⟨226, 237, 267, 270, 215321027122⟩)) (.leaf ⟨227, 236, 271, 277, 146602599211⟩)) (.splitStart 244 (.splitStart 240 (.splitStart 239 (.leaf ⟨238, 238, 260, 260, 73318674737⟩) (.leaf ⟨239, 239, 261, 261, 150628082451⟩)) (.leaf ⟨240, 241, 262, 263, 211026055697⟩)) (.splitStart 248 (.leaf ⟨244, 247, 265, 266, 73319653921⟩) (.leaf ⟨248, 249, 269, 270, 73301831971⟩)))) (.splitStart 243 (.leaf ⟨229, 242, 278, 293, 215589528363⟩) (.leaf ⟨243, 254, 279, 292, 215337804323⟩)))) (.leaf ⟨202, 255, 295, 333, 288603976267⟩)) (.leaf ⟨202, 255, 334, 425, 288624458683⟩)))

theorem join_16_15_s : Certified 16 15 false :=
  ⟨data_16_15_s, by decide +kernel⟩

theorem crossing (b : Fin 17) (different : (16 : Fin 17) ≠ b) : Certified 16 b false := by
  have hv : b.val ≠ 16 := fun eq => different (Fin.ext eq).symm
  have parts : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 5 ∨ b.val = 6 ∨ b.val = 7 ∨ b.val = 8 ∨ b.val = 9 ∨ b.val = 10 ∨ b.val = 11 ∨ b.val = 12 ∨ b.val = 13 ∨ b.val = 14 ∨ b.val = 15 := by omega
  rcases parts with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · have he : b = (0 : Fin 17) := Fin.ext h0
    subst b
    exact join_16_0_s
  · have he : b = (1 : Fin 17) := Fin.ext h1
    subst b
    exact join_16_1_s
  · have he : b = (2 : Fin 17) := Fin.ext h2
    subst b
    exact join_16_2_s
  · have he : b = (3 : Fin 17) := Fin.ext h3
    subst b
    exact join_16_3_s
  · have he : b = (4 : Fin 17) := Fin.ext h4
    subst b
    exact join_16_4_s
  · have he : b = (5 : Fin 17) := Fin.ext h5
    subst b
    exact join_16_5_s
  · have he : b = (6 : Fin 17) := Fin.ext h6
    subst b
    exact join_16_6_s
  · have he : b = (7 : Fin 17) := Fin.ext h7
    subst b
    exact join_16_7_s
  · have he : b = (8 : Fin 17) := Fin.ext h8
    subst b
    exact join_16_8_s
  · have he : b = (9 : Fin 17) := Fin.ext h9
    subst b
    exact join_16_9_s
  · have he : b = (10 : Fin 17) := Fin.ext h10
    subst b
    exact join_16_10_s
  · have he : b = (11 : Fin 17) := Fin.ext h11
    subst b
    exact join_16_11_s
  · have he : b = (12 : Fin 17) := Fin.ext h12
    subst b
    exact join_16_12_s
  · have he : b = (13 : Fin 17) := Fin.ext h13
    subst b
    exact join_16_13_s
  · have he : b = (14 : Fin 17) := Fin.ext h14
    subst b
    exact join_16_14_s
  · have he : b = (15 : Fin 17) := Fin.ext h15
    subst b
    exact join_16_15_s

theorem interior : Certified 16 (nextLetter 16) true := join_16_0_i
end Tangrams.Certificate.Row16
