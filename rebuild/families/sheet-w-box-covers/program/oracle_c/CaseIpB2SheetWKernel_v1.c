// Lean compiler output
// Module: CaseIpB2SheetWKernel_v1
// Imports: public import Init public meta import Init public import CaseIpB2KronTM2Defs_v1
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* l_Smale6AllMasses_CaseIpB2_KronTM2_kVar(lean_object*, lean_object*, lean_object*);
lean_object* l_Smale6AllMasses_CaseIpB2_KronTM2_kVarC(lean_object*, lean_object*, lean_object*);
lean_object* l_Smale6AllMasses_CaseIpB2_KronTM2_kFromPacked(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(lean_object*, lean_object*);
lean_object* l_Smale6AllMasses_CaseIpB2_KronTM2_kScaleN(lean_object*, lean_object*);
extern lean_object* l_Smale6AllMasses_CaseIpB2_KronTM2_kOne;
lean_object* l_Smale6AllMasses_CaseIpB2_KronTM2_kAdd(lean_object*, lean_object*);
lean_object* l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_Smale6AllMasses_CaseIpB2_KronTM2_verifyRoot(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Smale6AllMasses_CaseIpB2_KronTM2_slotOf(lean_object*, lean_object*);
lean_object* l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(lean_object*, lean_object*);
lean_object* l_Smale6AllMasses_CaseIpB2_KronTM2_kNeg(lean_object*);
lean_object* l_Smale6AllMasses_CaseIpB2_KronTM2_kCb(lean_object*);
lean_object* l_Smale6AllMasses_CaseIpB2_KronTM2_kPow5(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t l_Smale6AllMasses_CaseIpB2_KronTM2_kNz(lean_object*);
extern lean_object* l_Smale6AllMasses_CaseIpB2_KronTM2_kZero;
lean_object* l_Smale6AllMasses_CaseIpB2_KronTM2_kMulUnit(lean_object*, lean_object*, lean_object*);
lean_object* l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(lean_object*);
lean_object* l_Smale6AllMasses_CaseIpB2_KronTM2_powLo(lean_object*, lean_object*);
lean_object* l_Smale6AllMasses_CaseIpB2_KronTM2_mulLo(lean_object*, lean_object*);
lean_object* l_Smale6AllMasses_CaseIpB2_KronTM2_powHi(lean_object*, lean_object*);
lean_object* l_Smale6AllMasses_CaseIpB2_KronTM2_mulHi(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
lean_object* l_Smale6AllMasses_CaseIpB2_KronTM2_cAbsHi(lean_object*, lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
static lean_once_cell_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__RE___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__RE___closed__0;
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__RE;
static lean_once_cell_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__IM___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__IM___closed__0;
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__IM;
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM2__RE;
static lean_once_cell_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM2__IM___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM2__IM___closed__0;
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM2__IM;
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_kErr(lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_kErr___boxed(lean_object*);
static lean_once_cell_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_kDisk___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_kDisk___closed__0;
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_kDisk(lean_object*);
static lean_once_cell_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck___closed__0;
static lean_once_cell_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck___closed__1;
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck(lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck___boxed(lean_object*);
static lean_once_cell_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_unbiasI___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_unbiasI___closed__0;
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_unbiasI(lean_object*);
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_kM1Kill(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_kM1Kill___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_kModNeq(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_kModNeq___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_kSolveW(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_kSolveW___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_kSolveQ0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_kSolveQ0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_kQ0DiskCheck(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_kQ0DiskCheck___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_mkMainCtx(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_mkMainCtx___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode03(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode03___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBranch(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBranch___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBranches3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBranches3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBoxCtx(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBoxCtx___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBox___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBox___closed__0;
static lean_once_cell_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBox___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBox___closed__1;
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBox(lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBox___boxed(lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBoxList_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBoxList_spec__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBoxList(lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBoxList___boxed(lean_object*);
static lean_object* _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__RE___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = lean_cstr_to_nat("340282366920938463454151235394913435648");
return v___x_1_;
}
}
static lean_object* _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__RE(void){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_once(&l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__RE___closed__0, &l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__RE___closed__0_once, _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__RE___closed__0);
return v___x_2_;
}
}
static lean_object* _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__IM___closed__0(void){
_start:
{
lean_object* v___x_3_; 
v___x_3_ = lean_cstr_to_nat("340282366920938463479349956416710726557");
return v___x_3_;
}
}
static lean_object* _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__IM(void){
_start:
{
lean_object* v___x_4_; 
v___x_4_ = lean_obj_once(&l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__IM___closed__0, &l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__IM___closed__0_once, _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__IM___closed__0);
return v___x_4_;
}
}
static lean_object* _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM2__RE(void){
_start:
{
lean_object* v___x_5_; 
v___x_5_ = lean_obj_once(&l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__RE___closed__0, &l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__RE___closed__0_once, _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__RE___closed__0);
return v___x_5_;
}
}
static lean_object* _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM2__IM___closed__0(void){
_start:
{
lean_object* v___x_6_; 
v___x_6_ = lean_cstr_to_nat("340282366920938463447399258446825696355");
return v___x_6_;
}
}
static lean_object* _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM2__IM(void){
_start:
{
lean_object* v___x_7_; 
v___x_7_ = lean_obj_once(&l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM2__IM___closed__0, &l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM2__IM___closed__0_once, _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM2__IM___closed__0);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_kErr(lean_object* v_a_8_){
_start:
{
lean_object* v_rem_9_; lean_object* v_n1_10_; lean_object* v_n2_11_; lean_object* v___x_12_; lean_object* v___x_13_; 
v_rem_9_ = lean_ctor_get(v_a_8_, 2);
v_n1_10_ = lean_ctor_get(v_a_8_, 3);
v_n2_11_ = lean_ctor_get(v_a_8_, 4);
v___x_12_ = lean_nat_add(v_n1_10_, v_n2_11_);
v___x_13_ = lean_nat_add(v___x_12_, v_rem_9_);
lean_dec(v___x_12_);
return v___x_13_;
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_kErr___boxed(lean_object* v_a_14_){
_start:
{
lean_object* v_res_15_; 
v_res_15_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_kErr(v_a_14_);
lean_dec_ref(v_a_14_);
return v_res_15_;
}
}
static lean_object* _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_kDisk___closed__0(void){
_start:
{
lean_object* v___x_16_; 
v___x_16_ = lean_cstr_to_nat("4224710479624648623571293893645182088899275743411115085333121135803298593870045342582572943654220062666802816743591921220882654947799556959030357715360017796587889857148481258490273320982044683875018287331364780701557578559842888423835420200358220793422955232044049706148758063343724803514289647946919413906424926059419388805588066185894148739150997031957872091334476684670589561091913592162743423696445841822078041242619333154353325443001059732188422638853573057786162596346464463498369514537720266472119552003240551194616944466924309629175117077320153881510079443299296016007194670396127953908234696679018910283515983481428172301723758688201635305040900964592494812744377093802494185013663850805482938970636133922102625418796430944617558373223325988007403319312043307565304423083900846567735721361371991303542136843254706400716779916326754448227628125762318352058920912209939464821345002656477263989750342047908547747035919859959079514281219431183503823648258844939440203961053951404152652594954940945963110759068082936917512087667187825382349955418652594200017823665373288733649444272467660121856730192566194739666037416131681957315757365820641873652830390958568991134287999957549659197799104827078431506473227521645142833212600330014879051073773895634106249050054437299805526818118034013544917384364737027761474150104580748933409807338907278311861092975876633266812199018726504068970706185588772164399231992410976070299331794886862180724329175914151384083715825025353927324816451027976066298067350300500519733495375536684679899328588939247073222660736476275481927684745499411992930207249390474919377064519243551842933962160300328161129627443452550614936476853252199615077614081395500540076373641329030991652137182466576399071727775045582205115934881435010887725146680204261344975498673416633128264338957720868222435156407491961633752449934186757660250547215140604608948162259288107122894774008030960296921332922212054840119358658384529018950949547512704680370182917947619485988893220296463218583342184384697967170930464986250576559785982998720598914006171072629006005812089065075837890939479953720226990829878372711360651384726430234326141961349265042093595343670336335007034578227281564895497462918547296646065514348768243924114306662334251853830542767917140104294663255520679182896445898030402284013735741187661078156799694663515450466007258714186292208498836638899649592321590770228092644668086090841108234475723122950871307782731813752086275004938831835910509363456859960538538782996810070854505518071109129554334714293785045816348185986345875839847406955916243845428235993528887705730706968299509400904964708422398387031923949255945755369747321111149407836685231076148608904212416201184870077147062105995404763257827859411742732316656474083413915467416736409379683082171681013323324174538556292257365911006340656704487399063565277587931651508660597798058076072500100750791604633370999473675190431718724518906515301240873166807017806797081326445376887679493027259571981415046184960");
return v___x_16_;
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_kDisk(lean_object* v_r_17_){
_start:
{
lean_object* v___x_18_; lean_object* v___x_19_; uint8_t v___x_20_; lean_object* v___x_21_; 
v___x_18_ = lean_obj_once(&l_Smale6AllMasses_CaseIpB2_SheetWKernel_kDisk___closed__0, &l_Smale6AllMasses_CaseIpB2_SheetWKernel_kDisk___closed__0_once, _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_kDisk___closed__0);
v___x_19_ = lean_unsigned_to_nat(0u);
v___x_20_ = 1;
v___x_21_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v___x_21_, 0, v___x_18_);
lean_ctor_set(v___x_21_, 1, v___x_18_);
lean_ctor_set(v___x_21_, 2, v_r_17_);
lean_ctor_set(v___x_21_, 3, v___x_19_);
lean_ctor_set(v___x_21_, 4, v___x_19_);
lean_ctor_set(v___x_21_, 5, v___x_19_);
lean_ctor_set_uint8(v___x_21_, sizeof(void*)*6, v___x_20_);
return v___x_21_;
}
}
static lean_object* _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck___closed__0(void){
_start:
{
lean_object* v___x_22_; 
v___x_22_ = lean_cstr_to_nat("18446744073709551616");
return v___x_22_;
}
}
static lean_object* _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck___closed__1(void){
_start:
{
lean_object* v___x_23_; 
v___x_23_ = lean_cstr_to_nat("340282366920938463463374607431768211456");
return v___x_23_;
}
}
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck(lean_object* v_w_24_){
_start:
{
uint8_t v_ok_25_; 
v_ok_25_ = lean_ctor_get_uint8(v_w_24_, sizeof(void*)*6);
if (v_ok_25_ == 0)
{
return v_ok_25_;
}
else
{
lean_object* v_im_26_; lean_object* v___x_27_; lean_object* v___x_28_; uint8_t v___x_29_; 
v_im_26_ = lean_ctor_get(v_w_24_, 1);
v___x_27_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_w_24_);
v___x_28_ = lean_obj_once(&l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck___closed__0, &l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck___closed__0_once, _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck___closed__0);
v___x_29_ = lean_nat_dec_lt(v___x_27_, v___x_28_);
lean_dec(v___x_27_);
if (v___x_29_ == 0)
{
return v___x_29_;
}
else
{
lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; uint8_t v___x_35_; 
v___x_30_ = lean_obj_once(&l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck___closed__1, &l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck___closed__1_once, _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck___closed__1);
v___x_31_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_kErr(v_w_24_);
v___x_32_ = lean_nat_add(v___x_30_, v___x_31_);
lean_dec(v___x_31_);
v___x_33_ = lean_unsigned_to_nat(0u);
v___x_34_ = l_Smale6AllMasses_CaseIpB2_KronTM2_slotOf(v_im_26_, v___x_33_);
v___x_35_ = lean_nat_dec_lt(v___x_32_, v___x_34_);
lean_dec(v___x_34_);
lean_dec(v___x_32_);
return v___x_35_;
}
}
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck___boxed(lean_object* v_w_36_){
_start:
{
uint8_t v_res_37_; lean_object* v_r_38_; 
v_res_37_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck(v_w_36_);
lean_dec_ref(v_w_36_);
v_r_38_ = lean_box(v_res_37_);
return v_r_38_;
}
}
static lean_object* _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_unbiasI___closed__0(void){
_start:
{
lean_object* v___x_39_; lean_object* v___x_40_; 
v___x_39_ = lean_obj_once(&l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck___closed__1, &l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck___closed__1_once, _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck___closed__1);
v___x_40_ = lean_nat_to_int(v___x_39_);
return v___x_40_;
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_unbiasI(lean_object* v_n_41_){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; 
v___x_42_ = lean_nat_to_int(v_n_41_);
v___x_43_ = lean_obj_once(&l_Smale6AllMasses_CaseIpB2_SheetWKernel_unbiasI___closed__0, &l_Smale6AllMasses_CaseIpB2_SheetWKernel_unbiasI___closed__0_once, _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_unbiasI___closed__0);
v___x_44_ = lean_int_sub(v___x_42_, v___x_43_);
lean_dec(v___x_42_);
return v___x_44_;
}
}
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_kM1Kill(lean_object* v_a_45_, lean_object* v_b_46_){
_start:
{
uint8_t v_ok_47_; 
v_ok_47_ = lean_ctor_get_uint8(v_a_45_, sizeof(void*)*6);
if (v_ok_47_ == 0)
{
return v_ok_47_;
}
else
{
uint8_t v_ok_48_; 
v_ok_48_ = lean_ctor_get_uint8(v_b_46_, sizeof(void*)*6);
if (v_ok_48_ == 0)
{
return v_ok_48_;
}
else
{
lean_object* v_re_49_; lean_object* v_im_50_; lean_object* v_re_51_; lean_object* v_im_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v_ar_55_; lean_object* v___x_56_; lean_object* v_ai_57_; lean_object* v___x_58_; lean_object* v_br_59_; lean_object* v___x_60_; lean_object* v_bi_61_; lean_object* v_eA_62_; lean_object* v_eB_63_; lean_object* v_cA_64_; lean_object* v_cB_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v_err_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v_pim_74_; uint8_t v___x_75_; 
v_re_49_ = lean_ctor_get(v_a_45_, 0);
v_im_50_ = lean_ctor_get(v_a_45_, 1);
v_re_51_ = lean_ctor_get(v_b_46_, 0);
v_im_52_ = lean_ctor_get(v_b_46_, 1);
v___x_53_ = lean_unsigned_to_nat(0u);
v___x_54_ = l_Smale6AllMasses_CaseIpB2_KronTM2_slotOf(v_re_49_, v___x_53_);
lean_inc(v___x_54_);
v_ar_55_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_unbiasI(v___x_54_);
v___x_56_ = l_Smale6AllMasses_CaseIpB2_KronTM2_slotOf(v_im_50_, v___x_53_);
lean_inc(v___x_56_);
v_ai_57_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_unbiasI(v___x_56_);
v___x_58_ = l_Smale6AllMasses_CaseIpB2_KronTM2_slotOf(v_re_51_, v___x_53_);
lean_inc(v___x_58_);
v_br_59_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_unbiasI(v___x_58_);
v___x_60_ = l_Smale6AllMasses_CaseIpB2_KronTM2_slotOf(v_im_52_, v___x_53_);
lean_inc(v___x_60_);
v_bi_61_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_unbiasI(v___x_60_);
v_eA_62_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_kErr(v_a_45_);
v_eB_63_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_kErr(v_b_46_);
v_cA_64_ = l_Smale6AllMasses_CaseIpB2_KronTM2_cAbsHi(v___x_54_, v___x_56_);
lean_dec(v___x_56_);
lean_dec(v___x_54_);
v_cB_65_ = l_Smale6AllMasses_CaseIpB2_KronTM2_cAbsHi(v___x_58_, v___x_60_);
lean_dec(v___x_60_);
lean_dec(v___x_58_);
v___x_66_ = lean_nat_mul(v_eA_62_, v_cB_65_);
lean_dec(v_cB_65_);
v___x_67_ = lean_nat_mul(v_cA_64_, v_eB_63_);
lean_dec(v_cA_64_);
v___x_68_ = lean_nat_add(v___x_66_, v___x_67_);
lean_dec(v___x_67_);
lean_dec(v___x_66_);
v___x_69_ = lean_nat_mul(v_eA_62_, v_eB_63_);
lean_dec(v_eB_63_);
lean_dec(v_eA_62_);
v___x_70_ = lean_nat_add(v___x_68_, v___x_69_);
lean_dec(v___x_69_);
lean_dec(v___x_68_);
v_err_71_ = lean_nat_to_int(v___x_70_);
v___x_72_ = lean_int_mul(v_ai_57_, v_br_59_);
v___x_73_ = lean_int_mul(v_ar_55_, v_bi_61_);
v_pim_74_ = lean_int_sub(v___x_72_, v___x_73_);
lean_dec(v___x_73_);
lean_dec(v___x_72_);
v___x_75_ = lean_int_dec_lt(v_err_71_, v_pim_74_);
if (v___x_75_ == 0)
{
lean_object* v___x_76_; uint8_t v___x_77_; 
v___x_76_ = lean_int_neg(v_err_71_);
lean_dec(v_err_71_);
v___x_77_ = lean_int_dec_lt(v_pim_74_, v___x_76_);
lean_dec(v_pim_74_);
if (v___x_77_ == 0)
{
lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v_pre_80_; uint8_t v___x_81_; 
v___x_78_ = lean_int_mul(v_ar_55_, v_br_59_);
lean_dec(v_br_59_);
lean_dec(v_ar_55_);
v___x_79_ = lean_int_mul(v_ai_57_, v_bi_61_);
lean_dec(v_bi_61_);
lean_dec(v_ai_57_);
v_pre_80_ = lean_int_add(v___x_78_, v___x_79_);
lean_dec(v___x_79_);
lean_dec(v___x_78_);
v___x_81_ = lean_int_dec_lt(v_pre_80_, v___x_76_);
lean_dec(v___x_76_);
lean_dec(v_pre_80_);
if (v___x_81_ == 0)
{
return v___x_81_;
}
else
{
return v_ok_48_;
}
}
else
{
lean_dec(v___x_76_);
lean_dec(v_bi_61_);
lean_dec(v_br_59_);
lean_dec(v_ai_57_);
lean_dec(v_ar_55_);
return v_ok_48_;
}
}
else
{
lean_dec(v_pim_74_);
lean_dec(v_err_71_);
lean_dec(v_bi_61_);
lean_dec(v_br_59_);
lean_dec(v_ai_57_);
lean_dec(v_ar_55_);
return v_ok_48_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_kM1Kill___boxed(lean_object* v_a_82_, lean_object* v_b_83_){
_start:
{
uint8_t v_res_84_; lean_object* v_r_85_; 
v_res_84_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_kM1Kill(v_a_82_, v_b_83_);
lean_dec_ref(v_b_83_);
lean_dec_ref(v_a_82_);
v_r_85_ = lean_box(v_res_84_);
return v_r_85_;
}
}
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_kModNeq(lean_object* v_loA_86_, lean_object* v_hiA_87_, lean_object* v_loB_88_, lean_object* v_hiB_89_){
_start:
{
uint8_t v___x_90_; 
v___x_90_ = lean_nat_dec_lt(v_hiB_89_, v_loA_86_);
if (v___x_90_ == 0)
{
uint8_t v___x_91_; 
v___x_91_ = lean_nat_dec_lt(v_hiA_87_, v_loB_88_);
return v___x_91_;
}
else
{
return v___x_90_;
}
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_kModNeq___boxed(lean_object* v_loA_92_, lean_object* v_hiA_93_, lean_object* v_loB_94_, lean_object* v_hiB_95_){
_start:
{
uint8_t v_res_96_; lean_object* v_r_97_; 
v_res_96_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_kModNeq(v_loA_92_, v_hiA_93_, v_loB_94_, v_hiB_95_);
lean_dec(v_hiB_95_);
lean_dec(v_loB_94_);
lean_dec(v_hiA_93_);
lean_dec(v_loA_92_);
v_r_97_ = lean_box(v_res_96_);
return v_r_97_;
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_kSolveW(lean_object* v_x2_98_, lean_object* v_s3_99_, lean_object* v_wre_100_, lean_object* v_wim_101_, lean_object* v_ywr_102_, lean_object* v_ywi_103_){
_start:
{
lean_object* v___x_104_; uint8_t v___x_105_; lean_object* v_wcc_106_; uint8_t v_ok_107_; 
v___x_104_ = lean_unsigned_to_nat(0u);
v___x_105_ = 1;
v_wcc_106_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kFromPacked(v_wre_100_, v_wim_101_, v___x_104_, v___x_105_);
v_ok_107_ = lean_ctor_get_uint8(v_wcc_106_, sizeof(void*)*6);
if (v_ok_107_ == 0)
{
lean_object* v___x_108_; 
lean_dec_ref(v_wcc_106_);
v___x_108_ = lean_box(0);
return v___x_108_;
}
else
{
lean_object* v_s3__2_109_; lean_object* v_s3__3_110_; lean_object* v___x_111_; lean_object* v_c1_112_; uint8_t v_ok_113_; 
v_s3__2_109_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_s3_99_, v_s3_99_);
v_s3__3_110_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_s3__2_109_, v_s3_99_);
lean_dec_ref(v_s3__2_109_);
v___x_111_ = lean_unsigned_to_nat(2u);
v_c1_112_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kScaleN(v___x_111_, v_s3__3_110_);
v_ok_113_ = lean_ctor_get_uint8(v_c1_112_, sizeof(void*)*6);
if (v_ok_113_ == 0)
{
lean_object* v___x_114_; 
lean_dec_ref(v_c1_112_);
lean_dec_ref(v_s3__3_110_);
lean_dec_ref(v_wcc_106_);
v___x_114_ = lean_box(0);
return v___x_114_;
}
else
{
lean_object* v_x2__2_115_; lean_object* v_x2__3_116_; lean_object* v_s3__6_117_; lean_object* v_a23_118_; lean_object* v_c0_119_; lean_object* v___x_120_; lean_object* v_c2_121_; uint8_t v_ok_122_; 
v_x2__2_115_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_x2_98_, v_x2_98_);
v_x2__3_116_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_x2__2_115_, v_x2_98_);
lean_dec_ref(v_x2__2_115_);
v_s3__6_117_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_s3__3_110_, v_s3__3_110_);
v_a23_118_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_x2__3_116_, v_s3__6_117_);
lean_dec_ref(v_x2__3_116_);
v_c0_119_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kOne;
v___x_120_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kAdd(v_a23_118_, v_s3__6_117_);
v_c2_121_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kAdd(v___x_120_, v_c0_119_);
lean_dec_ref(v___x_120_);
v_ok_122_ = lean_ctor_get_uint8(v_c2_121_, sizeof(void*)*6);
if (v_ok_122_ == 0)
{
lean_object* v___x_123_; 
lean_dec_ref(v_c2_121_);
lean_dec_ref(v_a23_118_);
lean_dec_ref(v_s3__6_117_);
lean_dec_ref(v_c1_112_);
lean_dec_ref(v_s3__3_110_);
lean_dec_ref(v_wcc_106_);
v___x_123_ = lean_box(0);
return v___x_123_;
}
else
{
lean_object* v___x_124_; lean_object* v_c3_125_; uint8_t v_ok_126_; 
v___x_124_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_a23_118_, v_s3__3_110_);
lean_dec_ref(v_s3__3_110_);
v_c3_125_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kScaleN(v___x_111_, v___x_124_);
lean_dec_ref(v___x_124_);
v_ok_126_ = lean_ctor_get_uint8(v_c3_125_, sizeof(void*)*6);
if (v_ok_126_ == 0)
{
lean_object* v___x_127_; 
lean_dec_ref(v_c3_125_);
lean_dec_ref(v_c2_121_);
lean_dec_ref(v_a23_118_);
lean_dec_ref(v_s3__6_117_);
lean_dec_ref(v_c1_112_);
lean_dec_ref(v_wcc_106_);
v___x_127_ = lean_box(0);
return v___x_127_;
}
else
{
lean_object* v_c4_128_; uint8_t v_ok_129_; 
v_c4_128_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_a23_118_, v_s3__6_117_);
lean_dec_ref(v_s3__6_117_);
lean_dec_ref(v_a23_118_);
v_ok_129_ = lean_ctor_get_uint8(v_c4_128_, sizeof(void*)*6);
if (v_ok_129_ == 0)
{
lean_object* v___x_130_; 
lean_dec_ref(v_c4_128_);
lean_dec_ref(v_c3_125_);
lean_dec_ref(v_c2_121_);
lean_dec_ref(v_c1_112_);
lean_dec_ref(v_wcc_106_);
v___x_130_ = lean_box(0);
return v___x_130_;
}
else
{
lean_object* v_d1_131_; uint8_t v_ok_132_; 
v_d1_131_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kScaleN(v___x_111_, v_c2_121_);
v_ok_132_ = lean_ctor_get_uint8(v_d1_131_, sizeof(void*)*6);
if (v_ok_132_ == 0)
{
lean_object* v___x_133_; 
lean_dec_ref(v_d1_131_);
lean_dec_ref(v_c4_128_);
lean_dec_ref(v_c3_125_);
lean_dec_ref(v_c2_121_);
lean_dec_ref(v_c1_112_);
lean_dec_ref(v_wcc_106_);
v___x_133_ = lean_box(0);
return v___x_133_;
}
else
{
lean_object* v___x_134_; lean_object* v_d2_135_; uint8_t v_ok_136_; 
v___x_134_ = lean_unsigned_to_nat(3u);
v_d2_135_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kScaleN(v___x_134_, v_c3_125_);
v_ok_136_ = lean_ctor_get_uint8(v_d2_135_, sizeof(void*)*6);
if (v_ok_136_ == 0)
{
lean_object* v___x_137_; 
lean_dec_ref(v_d2_135_);
lean_dec_ref(v_d1_131_);
lean_dec_ref(v_c4_128_);
lean_dec_ref(v_c3_125_);
lean_dec_ref(v_c2_121_);
lean_dec_ref(v_c1_112_);
lean_dec_ref(v_wcc_106_);
v___x_137_ = lean_box(0);
return v___x_137_;
}
else
{
lean_object* v___x_138_; lean_object* v_d3_139_; uint8_t v_ok_140_; 
v___x_138_ = lean_unsigned_to_nat(4u);
v_d3_139_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kScaleN(v___x_138_, v_c4_128_);
v_ok_140_ = lean_ctor_get_uint8(v_d3_139_, sizeof(void*)*6);
if (v_ok_140_ == 0)
{
lean_object* v___x_141_; 
lean_dec_ref(v_d3_139_);
lean_dec_ref(v_d2_135_);
lean_dec_ref(v_d1_131_);
lean_dec_ref(v_c4_128_);
lean_dec_ref(v_c3_125_);
lean_dec_ref(v_c2_121_);
lean_dec_ref(v_c1_112_);
lean_dec_ref(v_wcc_106_);
v___x_141_ = lean_box(0);
return v___x_141_;
}
else
{
lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; 
v___x_142_ = lean_box(0);
lean_inc_ref(v_c4_128_);
v___x_143_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_143_, 0, v_c4_128_);
lean_ctor_set(v___x_143_, 1, v___x_142_);
lean_inc_ref(v_c3_125_);
v___x_144_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_144_, 0, v_c3_125_);
lean_ctor_set(v___x_144_, 1, v___x_143_);
lean_inc_ref(v_c2_121_);
v___x_145_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_145_, 0, v_c2_121_);
lean_ctor_set(v___x_145_, 1, v___x_144_);
lean_inc_ref(v_c1_112_);
v___x_146_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_146_, 0, v_c1_112_);
lean_ctor_set(v___x_146_, 1, v___x_145_);
v___x_147_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_147_, 0, v_c0_119_);
lean_ctor_set(v___x_147_, 1, v___x_146_);
v___x_148_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_148_, 0, v_d3_139_);
lean_ctor_set(v___x_148_, 1, v___x_142_);
v___x_149_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_149_, 0, v_d2_135_);
lean_ctor_set(v___x_149_, 1, v___x_148_);
v___x_150_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_150_, 0, v_d1_131_);
lean_ctor_set(v___x_150_, 1, v___x_149_);
v___x_151_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_151_, 0, v_c1_112_);
lean_ctor_set(v___x_151_, 1, v___x_150_);
v___x_152_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_c2_121_);
lean_dec_ref(v_c2_121_);
v___x_153_ = lean_nat_mul(v___x_111_, v___x_152_);
lean_dec(v___x_152_);
v___x_154_ = lean_unsigned_to_nat(6u);
v___x_155_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_c3_125_);
lean_dec_ref(v_c3_125_);
v___x_156_ = lean_nat_mul(v___x_154_, v___x_155_);
lean_dec(v___x_155_);
v___x_157_ = lean_unsigned_to_nat(12u);
v___x_158_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_c4_128_);
lean_dec_ref(v_c4_128_);
v___x_159_ = lean_nat_mul(v___x_157_, v___x_158_);
lean_dec(v___x_158_);
v___x_160_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_160_, 0, v___x_159_);
lean_ctor_set(v___x_160_, 1, v___x_142_);
v___x_161_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_161_, 0, v___x_156_);
lean_ctor_set(v___x_161_, 1, v___x_160_);
v___x_162_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_162_, 0, v___x_153_);
lean_ctor_set(v___x_162_, 1, v___x_161_);
v___x_163_ = l_Smale6AllMasses_CaseIpB2_KronTM2_verifyRoot(v___x_147_, v___x_151_, v___x_162_, v_wcc_106_, v_ywr_102_, v_ywi_103_);
lean_dec_ref(v_wcc_106_);
lean_dec_ref_known(v___x_162_, 2);
lean_dec_ref_known(v___x_151_, 2);
lean_dec_ref_known(v___x_147_, 2);
if (lean_obj_tag(v___x_163_) == 0)
{
return v___x_163_;
}
else
{
lean_object* v_val_164_; uint8_t v___x_165_; 
v_val_164_ = lean_ctor_get(v___x_163_, 0);
lean_inc(v_val_164_);
v___x_165_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck(v_val_164_);
lean_dec(v_val_164_);
if (v___x_165_ == 0)
{
lean_object* v___x_166_; 
lean_dec_ref_known(v___x_163_, 1);
v___x_166_ = lean_box(0);
return v___x_166_;
}
else
{
return v___x_163_;
}
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_kSolveW___boxed(lean_object* v_x2_167_, lean_object* v_s3_168_, lean_object* v_wre_169_, lean_object* v_wim_170_, lean_object* v_ywr_171_, lean_object* v_ywi_172_){
_start:
{
lean_object* v_res_173_; 
v_res_173_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_kSolveW(v_x2_167_, v_s3_168_, v_wre_169_, v_wim_170_, v_ywr_171_, v_ywi_172_);
lean_dec(v_ywi_172_);
lean_dec(v_ywr_171_);
lean_dec(v_wim_170_);
lean_dec(v_wre_169_);
lean_dec_ref(v_s3_168_);
lean_dec_ref(v_x2_167_);
return v_res_173_;
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_kSolveQ0(lean_object* v_M_174_, lean_object* v_rq_175_, lean_object* v_qre_176_, lean_object* v_qim_177_, lean_object* v_yqr_178_, lean_object* v_yqi_179_){
_start:
{
lean_object* v___x_180_; uint8_t v___x_181_; lean_object* v_qcc_182_; uint8_t v_ok_183_; 
v___x_180_ = lean_unsigned_to_nat(0u);
v___x_181_ = 1;
v_qcc_182_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kFromPacked(v_qre_176_, v_qim_177_, v___x_180_, v___x_181_);
v_ok_183_ = lean_ctor_get_uint8(v_qcc_182_, sizeof(void*)*6);
if (v_ok_183_ == 0)
{
lean_object* v___x_184_; 
lean_dec_ref(v_qcc_182_);
lean_dec_ref(v_rq_175_);
lean_dec_ref(v_M_174_);
v___x_184_ = lean_box(0);
return v___x_184_;
}
else
{
uint8_t v_ok_185_; 
v_ok_185_ = lean_ctor_get_uint8(v_M_174_, sizeof(void*)*6);
if (v_ok_185_ == 0)
{
lean_object* v___x_186_; 
lean_dec_ref(v_qcc_182_);
lean_dec_ref(v_rq_175_);
lean_dec_ref(v_M_174_);
v___x_186_ = lean_box(0);
return v___x_186_;
}
else
{
uint8_t v_ok_187_; 
v_ok_187_ = lean_ctor_get_uint8(v_rq_175_, sizeof(void*)*6);
if (v_ok_187_ == 0)
{
lean_object* v___x_188_; 
lean_dec_ref(v_qcc_182_);
lean_dec_ref(v_rq_175_);
lean_dec_ref(v_M_174_);
v___x_188_ = lean_box(0);
return v___x_188_;
}
else
{
lean_object* v_nrq_189_; uint8_t v_ok_190_; 
v_nrq_189_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kNeg(v_rq_175_);
v_ok_190_ = lean_ctor_get_uint8(v_nrq_189_, sizeof(void*)*6);
if (v_ok_190_ == 0)
{
lean_object* v___x_191_; 
lean_dec_ref(v_nrq_189_);
lean_dec_ref(v_qcc_182_);
lean_dec_ref(v_M_174_);
v___x_191_ = lean_box(0);
return v___x_191_;
}
else
{
lean_object* v___x_192_; lean_object* v_m3_193_; uint8_t v_ok_194_; 
v___x_192_ = lean_unsigned_to_nat(3u);
v_m3_193_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kScaleN(v___x_192_, v_M_174_);
v_ok_194_ = lean_ctor_get_uint8(v_m3_193_, sizeof(void*)*6);
if (v_ok_194_ == 0)
{
lean_object* v___x_195_; 
lean_dec_ref(v_m3_193_);
lean_dec_ref(v_nrq_189_);
lean_dec_ref(v_qcc_182_);
lean_dec_ref(v_M_174_);
v___x_195_ = lean_box(0);
return v___x_195_;
}
else
{
uint8_t v___x_196_; 
v___x_196_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kNz(v_M_174_);
if (v___x_196_ == 0)
{
lean_object* v___x_197_; 
lean_dec_ref(v_m3_193_);
lean_dec_ref(v_nrq_189_);
lean_dec_ref(v_qcc_182_);
lean_dec_ref(v_M_174_);
v___x_197_ = lean_box(0);
return v___x_197_;
}
else
{
lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; 
v___x_198_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kZero;
v___x_199_ = lean_box(0);
lean_inc_ref(v_M_174_);
v___x_200_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_200_, 0, v_M_174_);
lean_ctor_set(v___x_200_, 1, v___x_199_);
v___x_201_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_201_, 0, v___x_198_);
lean_ctor_set(v___x_201_, 1, v___x_200_);
v___x_202_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_202_, 0, v___x_198_);
lean_ctor_set(v___x_202_, 1, v___x_201_);
v___x_203_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_203_, 0, v_nrq_189_);
lean_ctor_set(v___x_203_, 1, v___x_202_);
v___x_204_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_204_, 0, v_m3_193_);
lean_ctor_set(v___x_204_, 1, v___x_199_);
v___x_205_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_205_, 0, v___x_198_);
lean_ctor_set(v___x_205_, 1, v___x_204_);
v___x_206_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_206_, 0, v___x_198_);
lean_ctor_set(v___x_206_, 1, v___x_205_);
v___x_207_ = lean_unsigned_to_nat(6u);
v___x_208_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_M_174_);
lean_dec_ref(v_M_174_);
v___x_209_ = lean_nat_mul(v___x_207_, v___x_208_);
lean_dec(v___x_208_);
v___x_210_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_210_, 0, v___x_209_);
lean_ctor_set(v___x_210_, 1, v___x_199_);
v___x_211_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_211_, 0, v___x_180_);
lean_ctor_set(v___x_211_, 1, v___x_210_);
v___x_212_ = l_Smale6AllMasses_CaseIpB2_KronTM2_verifyRoot(v___x_203_, v___x_206_, v___x_211_, v_qcc_182_, v_yqr_178_, v_yqi_179_);
lean_dec_ref(v_qcc_182_);
lean_dec_ref_known(v___x_211_, 2);
lean_dec_ref_known(v___x_206_, 2);
lean_dec_ref_known(v___x_203_, 2);
return v___x_212_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_kSolveQ0___boxed(lean_object* v_M_213_, lean_object* v_rq_214_, lean_object* v_qre_215_, lean_object* v_qim_216_, lean_object* v_yqr_217_, lean_object* v_yqi_218_){
_start:
{
lean_object* v_res_219_; 
v_res_219_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_kSolveQ0(v_M_213_, v_rq_214_, v_qre_215_, v_qim_216_, v_yqr_217_, v_yqi_218_);
lean_dec(v_yqi_218_);
lean_dec(v_yqr_217_);
lean_dec(v_qim_216_);
lean_dec(v_qre_215_);
return v_res_219_;
}
}
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_kQ0DiskCheck(lean_object* v_M_220_, lean_object* v_rq_221_, lean_object* v_qrad_222_){
_start:
{
uint8_t v_ok_223_; 
v_ok_223_ = lean_ctor_get_uint8(v_M_220_, sizeof(void*)*6);
if (v_ok_223_ == 0)
{
return v_ok_223_;
}
else
{
uint8_t v_ok_224_; 
v_ok_224_ = lean_ctor_get_uint8(v_rq_221_, sizeof(void*)*6);
if (v_ok_224_ == 0)
{
return v_ok_224_;
}
else
{
lean_object* v___x_225_; lean_object* v___x_226_; uint8_t v___x_227_; 
v___x_225_ = lean_unsigned_to_nat(0u);
v___x_226_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_M_220_);
v___x_227_ = lean_nat_dec_lt(v___x_225_, v___x_226_);
if (v___x_227_ == 0)
{
lean_dec(v___x_226_);
return v___x_227_;
}
else
{
lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; uint8_t v___x_236_; 
v___x_228_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_rq_221_);
v___x_229_ = lean_obj_once(&l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck___closed__0, &l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck___closed__0_once, _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck___closed__0);
v___x_230_ = lean_nat_mul(v___x_228_, v___x_229_);
lean_dec(v___x_228_);
v___x_231_ = lean_nat_mul(v___x_230_, v___x_229_);
lean_dec(v___x_230_);
v___x_232_ = lean_nat_mul(v___x_231_, v___x_229_);
lean_dec(v___x_231_);
v___x_233_ = lean_nat_mul(v___x_226_, v_qrad_222_);
lean_dec(v___x_226_);
v___x_234_ = lean_nat_mul(v___x_233_, v_qrad_222_);
lean_dec(v___x_233_);
v___x_235_ = lean_nat_mul(v___x_234_, v_qrad_222_);
lean_dec(v___x_234_);
v___x_236_ = lean_nat_dec_le(v___x_232_, v___x_235_);
lean_dec(v___x_235_);
lean_dec(v___x_232_);
return v___x_236_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_kQ0DiskCheck___boxed(lean_object* v_M_237_, lean_object* v_rq_238_, lean_object* v_qrad_239_){
_start:
{
uint8_t v_res_240_; lean_object* v_r_241_; 
v_res_240_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_kQ0DiskCheck(v_M_237_, v_rq_238_, v_qrad_239_);
lean_dec(v_qrad_239_);
lean_dec_ref(v_rq_238_);
lean_dec_ref(v_M_237_);
v_r_241_ = lean_box(v_res_240_);
return v_r_241_;
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_mkMainCtx(lean_object* v_x2_242_, lean_object* v_s3_243_, lean_object* v_W_244_, lean_object* v_P_245_){
_start:
{
lean_object* v_x2__2_246_; lean_object* v_x2__3_247_; lean_object* v_s3__2_248_; lean_object* v_s3__3_249_; lean_object* v_s3__4_250_; lean_object* v_s3__5_251_; lean_object* v_s3__6_252_; lean_object* v_a23_253_; lean_object* v_x2s32_254_; lean_object* v_00x22s34_255_; lean_object* v_s33W_256_; lean_object* v___x_257_; lean_object* v_M_258_; lean_object* v_W2_259_; lean_object* v_W3_260_; lean_object* v_W4_261_; lean_object* v_M2_262_; lean_object* v_M3_263_; lean_object* v_M4_264_; lean_object* v_s32W2_265_; lean_object* v_s36W2_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v_hX12_269_; lean_object* v___x_270_; lean_object* v_hX13_271_; lean_object* v_hX23_272_; lean_object* v_one__p__s32_273_; lean_object* v___x_274_; lean_object* v_msum_275_; lean_object* v_P2_276_; lean_object* v_P3_277_; lean_object* v_P6_278_; lean_object* v_D12_279_; lean_object* v___x_280_; lean_object* v_rq_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v_p3__p_284_; lean_object* v_p3_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v_u3x3__P_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v_G1_291_; lean_object* v_M2hX13_292_; lean_object* v_W2hX12_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v_C12__p_296_; lean_object* v_C12_297_; lean_object* v_M2rq_298_; lean_object* v_P2M2_299_; lean_object* v_P2M2p3_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v_diff13T__p_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v_00x24s38W4M4_308_; lean_object* v_hX12__3_309_; lean_object* v_D12__3_310_; lean_object* v_D12__5_311_; lean_object* v_hX13__3_312_; lean_object* v___x_313_; 
v_x2__2_246_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_x2_242_, v_x2_242_);
v_x2__3_247_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_x2__2_246_, v_x2_242_);
v_s3__2_248_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_s3_243_, v_s3_243_);
v_s3__3_249_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_s3__2_248_, v_s3_243_);
v_s3__4_250_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_s3__2_248_, v_s3__2_248_);
v_s3__5_251_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_s3__4_250_, v_s3_243_);
v_s3__6_252_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_s3__3_249_, v_s3__3_249_);
v_a23_253_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_x2__3_247_, v_s3__6_252_);
lean_dec_ref(v_x2__3_247_);
v_x2s32_254_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_x2_242_, v_s3__2_248_);
v_00x22s34_255_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_x2__2_246_, v_s3__4_250_);
lean_dec_ref(v_s3__4_250_);
v_s33W_256_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_s3__3_249_, v_W_244_);
v___x_257_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kOne;
v_M_258_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kAdd(v___x_257_, v_s33W_256_);
v_W2_259_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_W_244_, v_W_244_);
v_W3_260_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_W2_259_, v_W_244_);
v_W4_261_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_W2_259_, v_W2_259_);
v_M2_262_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_M_258_, v_M_258_);
v_M3_263_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_M2_262_, v_M_258_);
v_M4_264_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_M2_262_, v_M2_262_);
v_s32W2_265_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_s3__2_248_, v_W2_259_);
v_s36W2_266_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_s3__6_252_, v_W2_259_);
v___x_267_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_x2__2_246_, v_s3__6_252_);
lean_dec_ref(v_x2__2_246_);
v___x_268_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_267_, v_W2_259_);
lean_dec_ref(v___x_267_);
v_hX12_269_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_268_, v___x_257_);
lean_dec_ref(v___x_268_);
v___x_270_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x22s34_255_, v_M2_262_);
v_hX13_271_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_270_, v___x_257_);
lean_dec_ref(v___x_270_);
v_hX23_272_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v_M2_262_, v_s32W2_265_);
v_one__p__s32_273_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kAdd(v___x_257_, v_s3__2_248_);
v___x_274_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kAdd(v_x2s32_254_, v___x_257_);
v_msum_275_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kAdd(v___x_274_, v_s3__2_248_);
lean_dec_ref(v___x_274_);
v_P2_276_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_P_245_, v_P_245_);
v_P3_277_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_P2_276_, v_P_245_);
v_P6_278_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_P3_277_, v_P3_277_);
v_D12_279_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v_P2_276_, v___x_257_);
v___x_280_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_s33W_256_, v_P3_277_);
v_rq_281_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kAdd(v___x_257_, v___x_280_);
lean_dec_ref(v___x_280_);
v___x_282_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_a23_253_, v_s3__3_249_);
v___x_283_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_282_, v_W3_260_);
lean_dec_ref(v___x_282_);
v_p3__p_284_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_283_, v_P_245_);
lean_dec_ref(v___x_283_);
v_p3_285_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_p3__p_284_, v_P2_276_);
v___x_286_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_a23_253_, v_s3__5_251_);
lean_dec_ref(v_s3__5_251_);
v___x_287_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_286_, v_W3_260_);
lean_dec_ref(v___x_286_);
v_u3x3__P_288_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_287_, v_P_245_);
lean_dec_ref(v___x_287_);
v___x_289_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_x2s32_254_, v_M2_262_);
v___x_290_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_289_, v_W2_259_);
lean_dec_ref(v___x_289_);
v_G1_291_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_290_, v_hX12_269_);
lean_dec_ref(v___x_290_);
v_M2hX13_292_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_M2_262_, v_hX13_271_);
v_W2hX12_293_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_W2_259_, v_hX12_269_);
lean_inc_ref(v_W2_259_);
v___x_294_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kNeg(v_W2_259_);
v___x_295_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_294_, v_hX12_269_);
lean_dec_ref(v___x_294_);
v_C12__p_296_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_295_, v_rq_281_);
lean_dec_ref(v___x_295_);
v_C12_297_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_C12__p_296_, v_P2_276_);
v_M2rq_298_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_M2_262_, v_rq_281_);
v_P2M2_299_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_P2_276_, v_M2_262_);
v_P2M2p3_300_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_P2M2_299_, v_p3_285_);
v___x_301_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x22s34_255_, v_M2hX13_292_);
v___x_302_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_301_, v_s3__3_249_);
lean_dec_ref(v___x_301_);
v___x_303_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_302_, v_W_244_);
lean_dec_ref(v___x_302_);
v___x_304_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_303_, v_P_245_);
lean_dec_ref(v___x_303_);
v_diff13T__p_305_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_304_, v_D12_279_);
lean_dec_ref(v___x_304_);
v___x_306_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x22s34_255_, v_00x22s34_255_);
v___x_307_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_306_, v_W4_261_);
lean_dec_ref(v___x_306_);
v_00x24s38W4M4_308_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_307_, v_M4_264_);
lean_dec_ref(v___x_307_);
v_hX12__3_309_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kCb(v_hX12_269_);
v_D12__3_310_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kCb(v_D12_279_);
v_D12__5_311_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kPow5(v_D12_279_);
v_hX13__3_312_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kCb(v_hX13_271_);
v___x_313_ = lean_alloc_ctor(0, 45, 0);
lean_ctor_set(v___x_313_, 0, v_s3__2_248_);
lean_ctor_set(v___x_313_, 1, v_s3__3_249_);
lean_ctor_set(v___x_313_, 2, v_s3__6_252_);
lean_ctor_set(v___x_313_, 3, v_W_244_);
lean_ctor_set(v___x_313_, 4, v_W2_259_);
lean_ctor_set(v___x_313_, 5, v_W3_260_);
lean_ctor_set(v___x_313_, 6, v_W4_261_);
lean_ctor_set(v___x_313_, 7, v_M_258_);
lean_ctor_set(v___x_313_, 8, v_M2_262_);
lean_ctor_set(v___x_313_, 9, v_M3_263_);
lean_ctor_set(v___x_313_, 10, v_M4_264_);
lean_ctor_set(v___x_313_, 11, v_a23_253_);
lean_ctor_set(v___x_313_, 12, v_x2s32_254_);
lean_ctor_set(v___x_313_, 13, v_00x22s34_255_);
lean_ctor_set(v___x_313_, 14, v_hX12_269_);
lean_ctor_set(v___x_313_, 15, v_hX13_271_);
lean_ctor_set(v___x_313_, 16, v_hX23_272_);
lean_ctor_set(v___x_313_, 17, v_msum_275_);
lean_ctor_set(v___x_313_, 18, v_one__p__s32_273_);
lean_ctor_set(v___x_313_, 19, v_P_245_);
lean_ctor_set(v___x_313_, 20, v_P2_276_);
lean_ctor_set(v___x_313_, 21, v_P3_277_);
lean_ctor_set(v___x_313_, 22, v_P6_278_);
lean_ctor_set(v___x_313_, 23, v_D12_279_);
lean_ctor_set(v___x_313_, 24, v_rq_281_);
lean_ctor_set(v___x_313_, 25, v_s33W_256_);
lean_ctor_set(v___x_313_, 26, v_p3__p_284_);
lean_ctor_set(v___x_313_, 27, v_p3_285_);
lean_ctor_set(v___x_313_, 28, v_u3x3__P_288_);
lean_ctor_set(v___x_313_, 29, v_G1_291_);
lean_ctor_set(v___x_313_, 30, v_M2hX13_292_);
lean_ctor_set(v___x_313_, 31, v_W2hX12_293_);
lean_ctor_set(v___x_313_, 32, v_C12__p_296_);
lean_ctor_set(v___x_313_, 33, v_C12_297_);
lean_ctor_set(v___x_313_, 34, v_M2rq_298_);
lean_ctor_set(v___x_313_, 35, v_P2M2_299_);
lean_ctor_set(v___x_313_, 36, v_P2M2p3_300_);
lean_ctor_set(v___x_313_, 37, v_diff13T__p_305_);
lean_ctor_set(v___x_313_, 38, v_s36W2_266_);
lean_ctor_set(v___x_313_, 39, v_00x24s38W4M4_308_);
lean_ctor_set(v___x_313_, 40, v_hX12__3_309_);
lean_ctor_set(v___x_313_, 41, v_D12__3_310_);
lean_ctor_set(v___x_313_, 42, v_D12__5_311_);
lean_ctor_set(v___x_313_, 43, v_hX13__3_312_);
lean_ctor_set(v___x_313_, 44, v_s32W2_265_);
return v___x_313_;
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_mkMainCtx___boxed(lean_object* v_x2_314_, lean_object* v_s3_315_, lean_object* v_W_316_, lean_object* v_P_317_){
_start:
{
lean_object* v_res_318_; 
v_res_318_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_mkMainCtx(v_x2_314_, v_s3_315_, v_W_316_, v_P_317_);
lean_dec_ref(v_s3_315_);
lean_dec_ref(v_x2_314_);
return v_res_318_;
}
}
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode7(lean_object* v_c_319_, lean_object* v_Q2_320_, lean_object* v_D13_321_, lean_object* v_D23_322_, lean_object* v_r2__1_323_, lean_object* v_r2__2_324_, lean_object* v_r2__3_325_, lean_object* v_r2__b_326_){
_start:
{
lean_object* v_W4_327_; lean_object* v_M2_328_; lean_object* v_M4_329_; lean_object* v_00x22s34_330_; lean_object* v_hX12_331_; lean_object* v_hX13_332_; lean_object* v_hX23_333_; lean_object* v_P6_334_; lean_object* v_p3_335_; lean_object* v_G1_336_; lean_object* v_s36W2_337_; lean_object* v_hX12__3_338_; lean_object* v_D12__3_339_; lean_object* v_hX13__3_340_; lean_object* v_Q6_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v_m12_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v_u12__0_347_; lean_object* v___x_348_; lean_object* v_u12__1_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v_u13__0_352_; lean_object* v___x_353_; lean_object* v_u13__1_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v_A12_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v_A13_361_; lean_object* v___x_362_; lean_object* v_B12_363_; lean_object* v___x_364_; lean_object* v_B23_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v_qa1_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v_qb1_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v_qc1_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v_v0_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v_v1_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v_qa2_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v_qb2_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v_qc2_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v_ac_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v_ab_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v_bc_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v_resT_415_; uint8_t v_ok_416_; 
v_W4_327_ = lean_ctor_get(v_c_319_, 6);
v_M2_328_ = lean_ctor_get(v_c_319_, 8);
v_M4_329_ = lean_ctor_get(v_c_319_, 10);
v_00x22s34_330_ = lean_ctor_get(v_c_319_, 13);
v_hX12_331_ = lean_ctor_get(v_c_319_, 14);
v_hX13_332_ = lean_ctor_get(v_c_319_, 15);
v_hX23_333_ = lean_ctor_get(v_c_319_, 16);
v_P6_334_ = lean_ctor_get(v_c_319_, 22);
v_p3_335_ = lean_ctor_get(v_c_319_, 27);
v_G1_336_ = lean_ctor_get(v_c_319_, 29);
v_s36W2_337_ = lean_ctor_get(v_c_319_, 38);
v_hX12__3_338_ = lean_ctor_get(v_c_319_, 40);
v_D12__3_339_ = lean_ctor_get(v_c_319_, 41);
v_hX13__3_340_ = lean_ctor_get(v_c_319_, 43);
v_Q6_341_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kCb(v_Q2_320_);
v___x_342_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX12_331_, v_r2__2_324_);
v___x_343_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX13_332_, v_r2__1_323_);
v_m12_344_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_342_, v___x_343_);
lean_dec_ref(v___x_343_);
lean_dec_ref(v___x_342_);
v___x_345_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x22s34_330_, v_r2__2_324_);
v___x_346_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX13_332_, v_r2__b_326_);
v_u12__0_347_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_345_, v___x_346_);
lean_dec_ref(v___x_346_);
v___x_348_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX13_332_, v_r2__3_325_);
v_u12__1_349_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_348_, v___x_345_);
lean_dec_ref(v___x_345_);
lean_dec_ref(v___x_348_);
v___x_350_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX12_331_, v_r2__b_326_);
v___x_351_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x22s34_330_, v_r2__1_323_);
v_u13__0_352_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_350_, v___x_351_);
lean_dec_ref(v___x_350_);
v___x_353_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX12_331_, v_r2__3_325_);
v_u13__1_354_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_351_, v___x_353_);
lean_dec_ref(v___x_353_);
lean_dec_ref(v___x_351_);
v___x_355_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_M2_328_, v_Q6_341_);
lean_dec_ref(v_Q6_341_);
v___x_356_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_355_, v_hX12__3_338_);
lean_dec_ref(v___x_355_);
v_A12_357_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_356_, v_D12__3_339_);
lean_dec_ref(v___x_356_);
v___x_358_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_s36W2_337_, v_P6_334_);
v___x_359_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_358_, v_hX13__3_340_);
lean_dec_ref(v___x_358_);
v___x_360_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kCb(v_D13_321_);
v_A13_361_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_359_, v___x_360_);
lean_dec_ref(v___x_360_);
lean_dec_ref(v___x_359_);
v___x_362_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_W4_327_, v_M4_329_);
v_B12_363_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_362_, v_A12_357_);
lean_dec_ref(v___x_362_);
v___x_364_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kCb(v_D23_322_);
v_B23_365_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX23_333_, v___x_364_);
lean_dec_ref(v___x_364_);
v___x_366_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_u12__1_349_, v_u12__1_349_);
v___x_367_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_A12_357_, v___x_366_);
v___x_368_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_u13__1_354_, v_u13__1_354_);
v___x_369_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_A13_361_, v___x_368_);
lean_dec_ref(v___x_368_);
v_qa1_370_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_367_, v___x_369_);
lean_dec_ref(v___x_369_);
lean_dec_ref(v___x_367_);
v___x_371_ = lean_unsigned_to_nat(2u);
v___x_372_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_A12_357_, v_u12__0_347_);
v___x_373_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_372_, v_u12__1_349_);
lean_dec_ref(v___x_372_);
v___x_374_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_A13_361_, v_u13__0_352_);
v___x_375_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_374_, v_u13__1_354_);
lean_dec_ref(v_u13__1_354_);
lean_dec_ref(v___x_374_);
v___x_376_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_373_, v___x_375_);
lean_dec_ref(v___x_375_);
lean_dec_ref(v___x_373_);
v_qb1_377_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kScaleN(v___x_371_, v___x_376_);
lean_dec_ref(v___x_376_);
v___x_378_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_u12__0_347_, v_u12__0_347_);
v___x_379_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_A12_357_, v___x_378_);
lean_dec_ref(v_A12_357_);
v___x_380_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_u13__0_352_, v_u13__0_352_);
lean_dec_ref(v_u13__0_352_);
v___x_381_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_A13_361_, v___x_380_);
lean_dec_ref(v___x_380_);
lean_dec_ref(v_A13_361_);
v_qc1_382_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_379_, v___x_381_);
lean_dec_ref(v___x_381_);
lean_dec_ref(v___x_379_);
v___x_383_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_G1_336_, v_u12__0_347_);
v___x_384_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_M2_328_, v_m12_344_);
v_v0_385_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kAdd(v___x_383_, v___x_384_);
lean_dec_ref(v___x_384_);
lean_dec_ref(v___x_383_);
v___x_386_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_G1_336_, v_u12__1_349_);
v___x_387_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_M2_328_, v_p3_335_);
v___x_388_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_387_, v_m12_344_);
lean_dec_ref(v_m12_344_);
lean_dec_ref(v___x_387_);
v_v1_389_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_386_, v___x_388_);
lean_dec_ref(v___x_388_);
lean_dec_ref(v___x_386_);
v___x_390_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_B12_363_, v___x_366_);
lean_dec_ref(v___x_366_);
v___x_391_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_v1_389_, v_v1_389_);
v___x_392_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_B23_365_, v___x_391_);
lean_dec_ref(v___x_391_);
v_qa2_393_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_390_, v___x_392_);
lean_dec_ref(v___x_392_);
lean_dec_ref(v___x_390_);
v___x_394_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_B12_363_, v_u12__0_347_);
lean_dec_ref(v_u12__0_347_);
v___x_395_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_394_, v_u12__1_349_);
lean_dec_ref(v_u12__1_349_);
lean_dec_ref(v___x_394_);
v___x_396_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_B23_365_, v_v0_385_);
v___x_397_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_396_, v_v1_389_);
lean_dec_ref(v_v1_389_);
lean_dec_ref(v___x_396_);
v___x_398_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_395_, v___x_397_);
lean_dec_ref(v___x_397_);
lean_dec_ref(v___x_395_);
v_qb2_399_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kScaleN(v___x_371_, v___x_398_);
lean_dec_ref(v___x_398_);
v___x_400_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_B12_363_, v___x_378_);
lean_dec_ref(v___x_378_);
lean_dec_ref(v_B12_363_);
v___x_401_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_v0_385_, v_v0_385_);
lean_dec_ref(v_v0_385_);
v___x_402_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_B23_365_, v___x_401_);
lean_dec_ref(v___x_401_);
lean_dec_ref(v_B23_365_);
v_qc2_403_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_400_, v___x_402_);
lean_dec_ref(v___x_402_);
lean_dec_ref(v___x_400_);
v___x_404_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_qa1_370_, v_qc2_403_);
v___x_405_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_qa2_393_, v_qc1_382_);
v_ac_406_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_404_, v___x_405_);
lean_dec_ref(v___x_405_);
lean_dec_ref(v___x_404_);
v___x_407_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_qa1_370_, v_qb2_399_);
lean_dec_ref(v_qa1_370_);
v___x_408_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_qa2_393_, v_qb1_377_);
lean_dec_ref(v_qa2_393_);
v_ab_409_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_407_, v___x_408_);
lean_dec_ref(v___x_408_);
lean_dec_ref(v___x_407_);
v___x_410_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_qb1_377_, v_qc2_403_);
lean_dec_ref(v_qc2_403_);
lean_dec_ref(v_qb1_377_);
v___x_411_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_qb2_399_, v_qc1_382_);
lean_dec_ref(v_qc1_382_);
lean_dec_ref(v_qb2_399_);
v_bc_412_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_410_, v___x_411_);
lean_dec_ref(v___x_411_);
lean_dec_ref(v___x_410_);
v___x_413_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_ac_406_, v_ac_406_);
lean_dec_ref(v_ac_406_);
v___x_414_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_ab_409_, v_bc_412_);
lean_dec_ref(v_bc_412_);
lean_dec_ref(v_ab_409_);
v_resT_415_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_413_, v___x_414_);
lean_dec_ref(v___x_414_);
lean_dec_ref(v___x_413_);
v_ok_416_ = lean_ctor_get_uint8(v_resT_415_, sizeof(void*)*6);
if (v_ok_416_ == 0)
{
lean_dec_ref(v_resT_415_);
return v_ok_416_;
}
else
{
uint8_t v___x_417_; 
v___x_417_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kNz(v_resT_415_);
lean_dec_ref(v_resT_415_);
return v___x_417_;
}
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode7___boxed(lean_object* v_c_418_, lean_object* v_Q2_419_, lean_object* v_D13_420_, lean_object* v_D23_421_, lean_object* v_r2__1_422_, lean_object* v_r2__2_423_, lean_object* v_r2__3_424_, lean_object* v_r2__b_425_){
_start:
{
uint8_t v_res_426_; lean_object* v_r_427_; 
v_res_426_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode7(v_c_418_, v_Q2_419_, v_D13_420_, v_D23_421_, v_r2__1_422_, v_r2__2_423_, v_r2__3_424_, v_r2__b_425_);
lean_dec_ref(v_r2__b_425_);
lean_dec_ref(v_r2__3_424_);
lean_dec_ref(v_r2__2_423_);
lean_dec_ref(v_r2__1_422_);
lean_dec_ref(v_D23_421_);
lean_dec_ref(v_D13_420_);
lean_dec_ref(v_Q2_419_);
lean_dec_ref(v_c_418_);
v_r_427_ = lean_box(v_res_426_);
return v_r_427_;
}
}
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode8(lean_object* v_c_428_, lean_object* v_Q2_429_, lean_object* v_D13_430_, lean_object* v_D23_431_, lean_object* v_r2__1_432_, lean_object* v_r2__2_433_, lean_object* v_r2__3_434_, lean_object* v_r2__b_435_, lean_object* v_trad_436_){
_start:
{
lean_object* v_W4_437_; lean_object* v_M2_438_; lean_object* v_M4_439_; lean_object* v_00x22s34_440_; lean_object* v_hX12_441_; lean_object* v_hX13_442_; lean_object* v_hX23_443_; lean_object* v_P6_444_; lean_object* v_p3_445_; lean_object* v_G1_446_; lean_object* v_s36W2_447_; lean_object* v_hX12__3_448_; lean_object* v_D12__3_449_; lean_object* v_hX13__3_450_; lean_object* v_Q6_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v_u12__1_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v_u13__1_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v_A12_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v_A13_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v_qa1_469_; uint8_t v_ok_470_; 
v_W4_437_ = lean_ctor_get(v_c_428_, 6);
v_M2_438_ = lean_ctor_get(v_c_428_, 8);
v_M4_439_ = lean_ctor_get(v_c_428_, 10);
v_00x22s34_440_ = lean_ctor_get(v_c_428_, 13);
v_hX12_441_ = lean_ctor_get(v_c_428_, 14);
v_hX13_442_ = lean_ctor_get(v_c_428_, 15);
v_hX23_443_ = lean_ctor_get(v_c_428_, 16);
v_P6_444_ = lean_ctor_get(v_c_428_, 22);
v_p3_445_ = lean_ctor_get(v_c_428_, 27);
v_G1_446_ = lean_ctor_get(v_c_428_, 29);
v_s36W2_447_ = lean_ctor_get(v_c_428_, 38);
v_hX12__3_448_ = lean_ctor_get(v_c_428_, 40);
v_D12__3_449_ = lean_ctor_get(v_c_428_, 41);
v_hX13__3_450_ = lean_ctor_get(v_c_428_, 43);
v_Q6_451_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kCb(v_Q2_429_);
v___x_452_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x22s34_440_, v_r2__2_433_);
v___x_453_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX13_442_, v_r2__3_434_);
v_u12__1_454_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_453_, v___x_452_);
lean_dec_ref(v___x_453_);
v___x_455_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x22s34_440_, v_r2__1_432_);
v___x_456_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX12_441_, v_r2__3_434_);
v_u13__1_457_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_455_, v___x_456_);
lean_dec_ref(v___x_456_);
v___x_458_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_M2_438_, v_Q6_451_);
lean_dec_ref(v_Q6_451_);
v___x_459_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_458_, v_hX12__3_448_);
lean_dec_ref(v___x_458_);
v_A12_460_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_459_, v_D12__3_449_);
lean_dec_ref(v___x_459_);
v___x_461_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_s36W2_447_, v_P6_444_);
v___x_462_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_461_, v_hX13__3_450_);
lean_dec_ref(v___x_461_);
v___x_463_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kCb(v_D13_430_);
v_A13_464_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_462_, v___x_463_);
lean_dec_ref(v___x_463_);
lean_dec_ref(v___x_462_);
v___x_465_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_u12__1_454_, v_u12__1_454_);
v___x_466_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_A12_460_, v___x_465_);
lean_dec_ref(v___x_465_);
v___x_467_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_u13__1_457_, v_u13__1_457_);
v___x_468_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_A13_464_, v___x_467_);
lean_dec_ref(v___x_467_);
v_qa1_469_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_466_, v___x_468_);
lean_dec_ref(v___x_468_);
lean_dec_ref(v___x_466_);
v_ok_470_ = lean_ctor_get_uint8(v_qa1_469_, sizeof(void*)*6);
if (v_ok_470_ == 0)
{
lean_dec_ref(v_qa1_469_);
lean_dec_ref(v_A13_464_);
lean_dec_ref(v_A12_460_);
lean_dec_ref(v_u13__1_457_);
lean_dec_ref(v___x_455_);
lean_dec_ref(v_u12__1_454_);
lean_dec_ref(v___x_452_);
lean_dec(v_trad_436_);
return v_ok_470_;
}
else
{
lean_object* v___x_471_; lean_object* v_u12__0_472_; lean_object* v___x_473_; lean_object* v_u13__0_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v_qb1_481_; uint8_t v_ok_482_; 
v___x_471_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX13_442_, v_r2__b_435_);
v_u12__0_472_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_452_, v___x_471_);
lean_dec_ref(v___x_471_);
lean_dec_ref(v___x_452_);
v___x_473_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX12_441_, v_r2__b_435_);
v_u13__0_474_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_473_, v___x_455_);
lean_dec_ref(v___x_455_);
lean_dec_ref(v___x_473_);
v___x_475_ = lean_unsigned_to_nat(2u);
v___x_476_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_A12_460_, v_u12__0_472_);
v___x_477_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_476_, v_u12__1_454_);
lean_dec_ref(v_u12__1_454_);
lean_dec_ref(v___x_476_);
v___x_478_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_A13_464_, v_u13__0_474_);
v___x_479_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_478_, v_u13__1_457_);
lean_dec_ref(v_u13__1_457_);
lean_dec_ref(v___x_478_);
v___x_480_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_477_, v___x_479_);
lean_dec_ref(v___x_479_);
lean_dec_ref(v___x_477_);
v_qb1_481_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kScaleN(v___x_475_, v___x_480_);
lean_dec_ref(v___x_480_);
v_ok_482_ = lean_ctor_get_uint8(v_qb1_481_, sizeof(void*)*6);
if (v_ok_482_ == 0)
{
lean_dec_ref(v_qb1_481_);
lean_dec_ref(v_u13__0_474_);
lean_dec_ref(v_u12__0_472_);
lean_dec_ref(v_qa1_469_);
lean_dec_ref(v_A13_464_);
lean_dec_ref(v_A12_460_);
lean_dec(v_trad_436_);
return v_ok_482_;
}
else
{
lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v_qc1_487_; uint8_t v_ok_488_; 
v___x_483_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_u12__0_472_, v_u12__0_472_);
lean_dec_ref(v_u12__0_472_);
v___x_484_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_A12_460_, v___x_483_);
lean_dec_ref(v___x_483_);
v___x_485_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_u13__0_474_, v_u13__0_474_);
lean_dec_ref(v_u13__0_474_);
v___x_486_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_A13_464_, v___x_485_);
lean_dec_ref(v___x_485_);
v_qc1_487_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_484_, v___x_486_);
lean_dec_ref(v___x_486_);
lean_dec_ref(v___x_484_);
v_ok_488_ = lean_ctor_get_uint8(v_qc1_487_, sizeof(void*)*6);
if (v_ok_488_ == 0)
{
lean_dec_ref(v_qc1_487_);
lean_dec_ref(v_qb1_481_);
lean_dec_ref(v_qa1_469_);
lean_dec_ref(v_A13_464_);
lean_dec_ref(v_A12_460_);
lean_dec(v_trad_436_);
return v_ok_488_;
}
else
{
lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; uint8_t v___x_500_; 
v___x_489_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_qb1_481_);
lean_dec_ref(v_qb1_481_);
v___x_490_ = lean_nat_mul(v___x_489_, v_trad_436_);
lean_dec(v___x_489_);
v___x_491_ = lean_obj_once(&l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck___closed__0, &l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck___closed__0_once, _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_kUhpCheck___closed__0);
v___x_492_ = lean_nat_mul(v___x_490_, v___x_491_);
lean_dec(v___x_490_);
v___x_493_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_qc1_487_);
lean_dec_ref(v_qc1_487_);
v___x_494_ = lean_nat_mul(v___x_493_, v___x_491_);
lean_dec(v___x_493_);
v___x_495_ = lean_nat_mul(v___x_494_, v___x_491_);
lean_dec(v___x_494_);
v___x_496_ = lean_nat_add(v___x_492_, v___x_495_);
lean_dec(v___x_495_);
lean_dec(v___x_492_);
v___x_497_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_qa1_469_);
lean_dec_ref(v_qa1_469_);
v___x_498_ = lean_nat_mul(v___x_497_, v_trad_436_);
lean_dec(v___x_497_);
v___x_499_ = lean_nat_mul(v___x_498_, v_trad_436_);
lean_dec(v___x_498_);
v___x_500_ = lean_nat_dec_lt(v___x_496_, v___x_499_);
lean_dec(v___x_499_);
lean_dec(v___x_496_);
if (v___x_500_ == 0)
{
lean_dec_ref(v_A13_464_);
lean_dec_ref(v_A12_460_);
lean_dec(v_trad_436_);
return v___x_500_;
}
else
{
lean_object* v___x_501_; lean_object* v_B12_502_; lean_object* v___x_503_; lean_object* v_B23_504_; lean_object* v_T__ball_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v_r1__rhs_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v_v__rhs_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v_p1_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v_q1_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v_r1_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v_p2_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v_q2_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v_r2_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v_ac_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v_ab_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v_bc_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v_resU_544_; uint8_t v_ok_545_; 
v___x_501_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_W4_437_, v_M4_439_);
v_B12_502_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_501_, v_A12_460_);
lean_dec_ref(v___x_501_);
v___x_503_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kCb(v_D23_431_);
v_B23_504_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX23_443_, v___x_503_);
lean_dec_ref(v___x_503_);
v_T__ball_505_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_kDisk(v_trad_436_);
v___x_506_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kOne;
v___x_507_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_506_, v_T__ball_505_);
v_r1__rhs_508_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x22s34_440_, v___x_507_);
lean_dec_ref(v___x_507_);
v___x_509_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_p3_445_, v_T__ball_505_);
lean_dec_ref(v_T__ball_505_);
v___x_510_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_506_, v___x_509_);
lean_dec_ref(v___x_509_);
v_v__rhs_511_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_M2_438_, v___x_510_);
lean_dec_ref(v___x_510_);
v___x_512_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX13_442_, v_hX13_442_);
v___x_513_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_A12_460_, v___x_512_);
lean_dec_ref(v___x_512_);
lean_dec_ref(v_A12_460_);
v___x_514_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX12_441_, v_hX12_441_);
v___x_515_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_A13_464_, v___x_514_);
lean_dec_ref(v___x_514_);
v_p1_516_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_513_, v___x_515_);
lean_dec_ref(v___x_515_);
lean_dec_ref(v___x_513_);
v___x_517_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_A13_464_, v_hX12_441_);
v___x_518_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_517_, v_r1__rhs_508_);
lean_dec_ref(v___x_517_);
v_q1_519_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kScaleN(v___x_475_, v___x_518_);
lean_dec_ref(v___x_518_);
v___x_520_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_r1__rhs_508_, v_r1__rhs_508_);
lean_dec_ref(v_r1__rhs_508_);
v___x_521_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_A13_464_, v___x_520_);
lean_dec_ref(v___x_520_);
lean_dec_ref(v_A13_464_);
v_r1_522_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kNeg(v___x_521_);
v___x_523_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_G1_446_, v_G1_446_);
v___x_524_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_B23_504_, v___x_523_);
lean_dec_ref(v___x_523_);
v_p2_525_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v_B12_502_, v___x_524_);
lean_dec_ref(v___x_524_);
lean_dec_ref(v_B12_502_);
v___x_526_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_B23_504_, v_G1_446_);
v___x_527_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_526_, v_v__rhs_511_);
lean_dec_ref(v___x_526_);
v___x_528_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kScaleN(v___x_475_, v___x_527_);
lean_dec_ref(v___x_527_);
v_q2_529_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kNeg(v___x_528_);
v___x_530_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_v__rhs_511_, v_v__rhs_511_);
lean_dec_ref(v_v__rhs_511_);
v___x_531_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_B23_504_, v___x_530_);
lean_dec_ref(v___x_530_);
lean_dec_ref(v_B23_504_);
v_r2_532_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kNeg(v___x_531_);
v___x_533_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_p1_516_, v_r2_532_);
v___x_534_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_p2_525_, v_r1_522_);
v_ac_535_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_533_, v___x_534_);
lean_dec_ref(v___x_534_);
lean_dec_ref(v___x_533_);
v___x_536_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_p1_516_, v_q2_529_);
lean_dec_ref(v_p1_516_);
v___x_537_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_p2_525_, v_q1_519_);
lean_dec_ref(v_p2_525_);
v_ab_538_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_536_, v___x_537_);
lean_dec_ref(v___x_537_);
lean_dec_ref(v___x_536_);
v___x_539_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_q1_519_, v_r2_532_);
lean_dec_ref(v_r2_532_);
lean_dec_ref(v_q1_519_);
v___x_540_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_q2_529_, v_r1_522_);
lean_dec_ref(v_r1_522_);
lean_dec_ref(v_q2_529_);
v_bc_541_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_539_, v___x_540_);
lean_dec_ref(v___x_540_);
lean_dec_ref(v___x_539_);
v___x_542_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_ac_535_, v_ac_535_);
lean_dec_ref(v_ac_535_);
v___x_543_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_ab_538_, v_bc_541_);
lean_dec_ref(v_bc_541_);
lean_dec_ref(v_ab_538_);
v_resU_544_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_542_, v___x_543_);
lean_dec_ref(v___x_543_);
lean_dec_ref(v___x_542_);
v_ok_545_ = lean_ctor_get_uint8(v_resU_544_, sizeof(void*)*6);
if (v_ok_545_ == 0)
{
lean_dec_ref(v_resU_544_);
return v_ok_545_;
}
else
{
uint8_t v___x_546_; 
v___x_546_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kNz(v_resU_544_);
lean_dec_ref(v_resU_544_);
return v___x_546_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode8___boxed(lean_object* v_c_547_, lean_object* v_Q2_548_, lean_object* v_D13_549_, lean_object* v_D23_550_, lean_object* v_r2__1_551_, lean_object* v_r2__2_552_, lean_object* v_r2__3_553_, lean_object* v_r2__b_554_, lean_object* v_trad_555_){
_start:
{
uint8_t v_res_556_; lean_object* v_r_557_; 
v_res_556_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode8(v_c_547_, v_Q2_548_, v_D13_549_, v_D23_550_, v_r2__1_551_, v_r2__2_552_, v_r2__3_553_, v_r2__b_554_, v_trad_555_);
lean_dec_ref(v_r2__b_554_);
lean_dec_ref(v_r2__3_553_);
lean_dec_ref(v_r2__2_552_);
lean_dec_ref(v_r2__1_551_);
lean_dec_ref(v_D23_550_);
lean_dec_ref(v_D13_549_);
lean_dec_ref(v_Q2_548_);
lean_dec_ref(v_c_547_);
v_r_557_ = lean_box(v_res_556_);
return v_r_557_;
}
}
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode6(lean_object* v_c_558_, lean_object* v_D13_559_, lean_object* v_D23_560_, lean_object* v_r2__1_561_, lean_object* v_r2__2_562_, lean_object* v_r2__b_563_, lean_object* v_c13__d12_564_, lean_object* v_Q12__p_565_){
_start:
{
lean_object* v_W2_566_; lean_object* v_M2_567_; lean_object* v_00x22s34_568_; lean_object* v_hX12_569_; lean_object* v_hX13_570_; lean_object* v_P2_571_; lean_object* v_D12_572_; lean_object* v_G1_573_; lean_object* v_C12_574_; lean_object* v_hX12__3_575_; lean_object* v_D12__5_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v_m12_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v_m1b_582_; lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v_m2b_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v_c23_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v_e1_592_; lean_object* v___x_593_; lean_object* v_e2_594_; lean_object* v___x_595_; lean_object* v_b3_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v_T__num_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v_A__m1_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v_B__m1_607_; uint8_t v___x_608_; 
v_W2_566_ = lean_ctor_get(v_c_558_, 4);
v_M2_567_ = lean_ctor_get(v_c_558_, 8);
v_00x22s34_568_ = lean_ctor_get(v_c_558_, 13);
v_hX12_569_ = lean_ctor_get(v_c_558_, 14);
v_hX13_570_ = lean_ctor_get(v_c_558_, 15);
v_P2_571_ = lean_ctor_get(v_c_558_, 20);
v_D12_572_ = lean_ctor_get(v_c_558_, 23);
v_G1_573_ = lean_ctor_get(v_c_558_, 29);
v_C12_574_ = lean_ctor_get(v_c_558_, 33);
v_hX12__3_575_ = lean_ctor_get(v_c_558_, 40);
v_D12__5_576_ = lean_ctor_get(v_c_558_, 42);
v___x_577_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX12_569_, v_r2__2_562_);
v___x_578_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX13_570_, v_r2__1_561_);
v_m12_579_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_577_, v___x_578_);
lean_dec_ref(v___x_578_);
lean_dec_ref(v___x_577_);
v___x_580_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX12_569_, v_r2__b_563_);
v___x_581_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x22s34_568_, v_r2__1_561_);
v_m1b_582_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_580_, v___x_581_);
lean_dec_ref(v___x_581_);
lean_dec_ref(v___x_580_);
v___x_583_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX13_570_, v_r2__b_563_);
v___x_584_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x22s34_568_, v_r2__2_562_);
v_m2b_585_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_583_, v___x_584_);
lean_dec_ref(v___x_584_);
lean_dec_ref(v___x_583_);
v___x_586_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x22s34_568_, v_P2_571_);
v___x_587_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_586_, v_D12_572_);
lean_dec_ref(v___x_586_);
v_c23_588_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_587_, v_D13_559_);
lean_dec_ref(v___x_587_);
v___x_589_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_C12_574_, v_D13_559_);
v___x_590_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_589_, v_D23_560_);
lean_dec_ref(v___x_589_);
v___x_591_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_c23_588_, v_G1_573_);
v_e1_592_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kAdd(v___x_590_, v___x_591_);
lean_dec_ref(v___x_591_);
lean_dec_ref(v___x_590_);
v___x_593_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_c13__d12_564_, v_D12_572_);
v_e2_594_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_593_, v_D23_560_);
lean_dec_ref(v___x_593_);
v___x_595_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_c23_588_, v_M2_567_);
lean_dec_ref(v_c23_588_);
v_b3_596_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kNeg(v___x_595_);
v___x_597_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_e1_592_, v_m2b_585_);
lean_dec_ref(v_m2b_585_);
lean_dec_ref(v_e1_592_);
v___x_598_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_e2_594_, v_m1b_582_);
lean_dec_ref(v_m1b_582_);
lean_dec_ref(v_e2_594_);
v___x_599_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_597_, v___x_598_);
lean_dec_ref(v___x_598_);
lean_dec_ref(v___x_597_);
v___x_600_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_b3_596_, v_m12_579_);
lean_dec_ref(v_m12_579_);
lean_dec_ref(v_b3_596_);
v_T__num_601_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kAdd(v___x_599_, v___x_600_);
lean_dec_ref(v___x_600_);
lean_dec_ref(v___x_599_);
v___x_602_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX12__3_575_, v_D12__5_576_);
v___x_603_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_Q12__p_565_, v_Q12__p_565_);
v_A__m1_604_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_602_, v___x_603_);
lean_dec_ref(v___x_603_);
lean_dec_ref(v___x_602_);
v___x_605_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_W2_566_, v_P2_571_);
v___x_606_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_T__num_601_, v_T__num_601_);
lean_dec_ref(v_T__num_601_);
v_B__m1_607_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_605_, v___x_606_);
lean_dec_ref(v___x_606_);
lean_dec_ref(v___x_605_);
v___x_608_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_kM1Kill(v_A__m1_604_, v_B__m1_607_);
lean_dec_ref(v_B__m1_607_);
lean_dec_ref(v_A__m1_604_);
return v___x_608_;
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode6___boxed(lean_object* v_c_609_, lean_object* v_D13_610_, lean_object* v_D23_611_, lean_object* v_r2__1_612_, lean_object* v_r2__2_613_, lean_object* v_r2__b_614_, lean_object* v_c13__d12_615_, lean_object* v_Q12__p_616_){
_start:
{
uint8_t v_res_617_; lean_object* v_r_618_; 
v_res_617_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode6(v_c_609_, v_D13_610_, v_D23_611_, v_r2__1_612_, v_r2__2_613_, v_r2__b_614_, v_c13__d12_615_, v_Q12__p_616_);
lean_dec_ref(v_Q12__p_616_);
lean_dec_ref(v_c13__d12_615_);
lean_dec_ref(v_r2__b_614_);
lean_dec_ref(v_r2__2_613_);
lean_dec_ref(v_r2__1_612_);
lean_dec_ref(v_D23_611_);
lean_dec_ref(v_D13_610_);
lean_dec_ref(v_c_609_);
v_r_618_ = lean_box(v_res_617_);
return v_r_618_;
}
}
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode03(lean_object* v_c_619_, lean_object* v_D13_620_, lean_object* v_D23_621_, lean_object* v_r2__1_622_, lean_object* v_r2__3_623_, lean_object* v_r2__b_624_, lean_object* v_t33_625_, lean_object* v_Q12__p_626_, uint8_t v_isMod_627_){
_start:
{
lean_object* v_00x22s34_628_; lean_object* v_hX12_629_; lean_object* v_hX13_630_; lean_object* v_P_631_; lean_object* v_P2_632_; lean_object* v_D12_633_; lean_object* v_rq_634_; lean_object* v_G1_635_; lean_object* v_C12_636_; lean_object* v_P2M2_637_; lean_object* v_s36W2_638_; lean_object* v_hX12__3_639_; lean_object* v_D12__5_640_; lean_object* v_hX13__3_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v_m13_644_; lean_object* v___x_645_; lean_object* v_m1b_646_; lean_object* v_m3b_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v_r31__d13_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v_Q13_659_; 
v_00x22s34_628_ = lean_ctor_get(v_c_619_, 13);
v_hX12_629_ = lean_ctor_get(v_c_619_, 14);
v_hX13_630_ = lean_ctor_get(v_c_619_, 15);
v_P_631_ = lean_ctor_get(v_c_619_, 19);
v_P2_632_ = lean_ctor_get(v_c_619_, 20);
v_D12_633_ = lean_ctor_get(v_c_619_, 23);
v_rq_634_ = lean_ctor_get(v_c_619_, 24);
v_G1_635_ = lean_ctor_get(v_c_619_, 29);
v_C12_636_ = lean_ctor_get(v_c_619_, 33);
v_P2M2_637_ = lean_ctor_get(v_c_619_, 35);
v_s36W2_638_ = lean_ctor_get(v_c_619_, 38);
v_hX12__3_639_ = lean_ctor_get(v_c_619_, 40);
v_D12__5_640_ = lean_ctor_get(v_c_619_, 42);
v_hX13__3_641_ = lean_ctor_get(v_c_619_, 43);
v___x_642_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX12_629_, v_r2__3_623_);
v___x_643_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x22s34_628_, v_r2__1_622_);
v_m13_644_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_642_, v___x_643_);
lean_dec_ref(v___x_642_);
v___x_645_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX12_629_, v_r2__b_624_);
v_m1b_646_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_645_, v___x_643_);
lean_dec_ref(v___x_643_);
lean_dec_ref(v___x_645_);
v_m3b_647_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v_r2__b_624_, v_r2__3_623_);
v___x_648_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_C12_636_, v_D23_621_);
v___x_649_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x22s34_628_, v_G1_635_);
v___x_650_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_649_, v_P2_632_);
lean_dec_ref(v___x_649_);
v___x_651_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_650_, v_D12_633_);
lean_dec_ref(v___x_650_);
v_r31__d13_652_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kAdd(v___x_648_, v___x_651_);
lean_dec_ref(v___x_651_);
lean_dec_ref(v___x_648_);
v___x_653_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_t33_625_, v_D12_633_);
v___x_654_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_653_, v_m1b_646_);
lean_dec_ref(v_m1b_646_);
lean_dec_ref(v___x_653_);
v___x_655_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_r31__d13_652_, v_m3b_647_);
lean_dec_ref(v_m3b_647_);
lean_dec_ref(v_r31__d13_652_);
v___x_656_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_P2M2_637_, v_D12_633_);
v___x_657_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_656_, v_m13_644_);
lean_dec_ref(v_m13_644_);
lean_dec_ref(v___x_656_);
v___x_658_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_655_, v___x_657_);
lean_dec_ref(v___x_657_);
lean_dec_ref(v___x_655_);
v_Q13_659_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_654_, v___x_658_);
lean_dec_ref(v___x_658_);
lean_dec_ref(v___x_654_);
if (v_isMod_627_ == 0)
{
lean_object* v___x_660_; lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v_K12__13_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v_K13__13_670_; lean_object* v_d1213_671_; uint8_t v_ok_672_; 
v___x_660_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_rq_634_, v_rq_634_);
v___x_661_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_660_, v_hX12__3_639_);
lean_dec_ref(v___x_660_);
v___x_662_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_661_, v_D12__5_640_);
lean_dec_ref(v___x_661_);
v___x_663_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_Q12__p_626_, v_Q12__p_626_);
v_K12__13_664_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_662_, v___x_663_);
lean_dec_ref(v___x_663_);
lean_dec_ref(v___x_662_);
v___x_665_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_s36W2_638_, v_hX13__3_641_);
v___x_666_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_665_, v_P2_632_);
lean_dec_ref(v___x_665_);
v___x_667_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kPow5(v_D13_620_);
v___x_668_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_666_, v___x_667_);
lean_dec_ref(v___x_667_);
lean_dec_ref(v___x_666_);
v___x_669_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_Q13_659_, v_Q13_659_);
lean_dec_ref(v_Q13_659_);
v_K13__13_670_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_668_, v___x_669_);
lean_dec_ref(v___x_669_);
lean_dec_ref(v___x_668_);
v_d1213_671_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v_K12__13_664_, v_K13__13_670_);
lean_dec_ref(v_K13__13_670_);
lean_dec_ref(v_K12__13_664_);
v_ok_672_ = lean_ctor_get_uint8(v_d1213_671_, sizeof(void*)*6);
if (v_ok_672_ == 0)
{
lean_dec_ref(v_d1213_671_);
return v_isMod_627_;
}
else
{
uint8_t v___x_673_; 
v___x_673_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kNz(v_d1213_671_);
lean_dec_ref(v_d1213_671_);
return v___x_673_;
}
}
else
{
uint8_t v_ok_674_; 
v_ok_674_ = lean_ctor_get_uint8(v_rq_634_, sizeof(void*)*6);
if (v_ok_674_ == 0)
{
lean_dec_ref(v_Q13_659_);
return v_ok_674_;
}
else
{
uint8_t v_ok_675_; 
v_ok_675_ = lean_ctor_get_uint8(v_hX12_629_, sizeof(void*)*6);
if (v_ok_675_ == 0)
{
lean_dec_ref(v_Q13_659_);
return v_ok_675_;
}
else
{
uint8_t v_ok_676_; 
v_ok_676_ = lean_ctor_get_uint8(v_D12_633_, sizeof(void*)*6);
if (v_ok_676_ == 0)
{
lean_dec_ref(v_Q13_659_);
return v_ok_676_;
}
else
{
uint8_t v_ok_677_; 
v_ok_677_ = lean_ctor_get_uint8(v_Q12__p_626_, sizeof(void*)*6);
if (v_ok_677_ == 0)
{
lean_dec_ref(v_Q13_659_);
return v_ok_677_;
}
else
{
uint8_t v_ok_678_; 
v_ok_678_ = lean_ctor_get_uint8(v_s36W2_638_, sizeof(void*)*6);
if (v_ok_678_ == 0)
{
lean_dec_ref(v_Q13_659_);
return v_ok_678_;
}
else
{
uint8_t v_ok_679_; 
v_ok_679_ = lean_ctor_get_uint8(v_hX13_630_, sizeof(void*)*6);
if (v_ok_679_ == 0)
{
lean_dec_ref(v_Q13_659_);
return v_ok_679_;
}
else
{
uint8_t v_ok_680_; 
v_ok_680_ = lean_ctor_get_uint8(v_P_631_, sizeof(void*)*6);
if (v_ok_680_ == 0)
{
lean_dec_ref(v_Q13_659_);
return v_ok_680_;
}
else
{
uint8_t v_ok_681_; 
v_ok_681_ = lean_ctor_get_uint8(v_D13_620_, sizeof(void*)*6);
if (v_ok_681_ == 0)
{
lean_dec_ref(v_Q13_659_);
return v_ok_681_;
}
else
{
uint8_t v_ok_682_; 
v_ok_682_ = lean_ctor_get_uint8(v_Q13_659_, sizeof(void*)*6);
if (v_ok_682_ == 0)
{
lean_dec_ref(v_Q13_659_);
return v_ok_682_;
}
else
{
lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v_k12__lo_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v_k12__hi_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v_k13__lo_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v_k13__hi_733_; uint8_t v___x_734_; 
v___x_683_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_rq_634_);
v___x_684_ = lean_unsigned_to_nat(2u);
v___x_685_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powLo(v___x_683_, v___x_684_);
lean_dec(v___x_683_);
v___x_686_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_hX12_629_);
v___x_687_ = lean_unsigned_to_nat(3u);
v___x_688_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powLo(v___x_686_, v___x_687_);
lean_dec(v___x_686_);
v___x_689_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulLo(v___x_685_, v___x_688_);
lean_dec(v___x_688_);
lean_dec(v___x_685_);
v___x_690_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_D12_633_);
v___x_691_ = lean_unsigned_to_nat(5u);
v___x_692_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powLo(v___x_690_, v___x_691_);
lean_dec(v___x_690_);
v___x_693_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulLo(v___x_689_, v___x_692_);
lean_dec(v___x_692_);
lean_dec(v___x_689_);
v___x_694_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_Q12__p_626_);
v___x_695_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powLo(v___x_694_, v___x_684_);
lean_dec(v___x_694_);
v_k12__lo_696_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulLo(v___x_693_, v___x_695_);
lean_dec(v___x_695_);
lean_dec(v___x_693_);
v___x_697_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_rq_634_);
v___x_698_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powHi(v___x_697_, v___x_684_);
lean_dec(v___x_697_);
v___x_699_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_hX12_629_);
v___x_700_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powHi(v___x_699_, v___x_687_);
lean_dec(v___x_699_);
v___x_701_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulHi(v___x_698_, v___x_700_);
lean_dec(v___x_700_);
lean_dec(v___x_698_);
v___x_702_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_D12_633_);
v___x_703_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powHi(v___x_702_, v___x_691_);
lean_dec(v___x_702_);
v___x_704_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulHi(v___x_701_, v___x_703_);
lean_dec(v___x_703_);
lean_dec(v___x_701_);
v___x_705_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_Q12__p_626_);
v___x_706_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powHi(v___x_705_, v___x_684_);
lean_dec(v___x_705_);
v_k12__hi_707_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulHi(v___x_704_, v___x_706_);
lean_dec(v___x_706_);
lean_dec(v___x_704_);
v___x_708_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_s36W2_638_);
v___x_709_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_hX13_630_);
v___x_710_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powLo(v___x_709_, v___x_687_);
lean_dec(v___x_709_);
v___x_711_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulLo(v___x_708_, v___x_710_);
lean_dec(v___x_710_);
lean_dec(v___x_708_);
v___x_712_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_P_631_);
v___x_713_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powLo(v___x_712_, v___x_684_);
lean_dec(v___x_712_);
v___x_714_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulLo(v___x_711_, v___x_713_);
lean_dec(v___x_713_);
lean_dec(v___x_711_);
v___x_715_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_D13_620_);
v___x_716_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powLo(v___x_715_, v___x_691_);
lean_dec(v___x_715_);
v___x_717_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulLo(v___x_714_, v___x_716_);
lean_dec(v___x_716_);
lean_dec(v___x_714_);
v___x_718_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_Q13_659_);
v___x_719_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powLo(v___x_718_, v___x_684_);
lean_dec(v___x_718_);
v_k13__lo_720_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulLo(v___x_717_, v___x_719_);
lean_dec(v___x_719_);
lean_dec(v___x_717_);
v___x_721_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_s36W2_638_);
v___x_722_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_hX13_630_);
v___x_723_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powHi(v___x_722_, v___x_687_);
lean_dec(v___x_722_);
v___x_724_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulHi(v___x_721_, v___x_723_);
lean_dec(v___x_723_);
lean_dec(v___x_721_);
v___x_725_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_P_631_);
v___x_726_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powHi(v___x_725_, v___x_684_);
lean_dec(v___x_725_);
v___x_727_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulHi(v___x_724_, v___x_726_);
lean_dec(v___x_726_);
lean_dec(v___x_724_);
v___x_728_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_D13_620_);
v___x_729_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powHi(v___x_728_, v___x_691_);
lean_dec(v___x_728_);
v___x_730_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulHi(v___x_727_, v___x_729_);
lean_dec(v___x_729_);
lean_dec(v___x_727_);
v___x_731_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_Q13_659_);
lean_dec_ref(v_Q13_659_);
v___x_732_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powHi(v___x_731_, v___x_684_);
lean_dec(v___x_731_);
v_k13__hi_733_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulHi(v___x_730_, v___x_732_);
lean_dec(v___x_732_);
lean_dec(v___x_730_);
v___x_734_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_kModNeq(v_k12__lo_696_, v_k12__hi_707_, v_k13__lo_720_, v_k13__hi_733_);
lean_dec(v_k13__hi_733_);
lean_dec(v_k13__lo_720_);
lean_dec(v_k12__hi_707_);
lean_dec(v_k12__lo_696_);
return v___x_734_;
}
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode03___boxed(lean_object* v_c_735_, lean_object* v_D13_736_, lean_object* v_D23_737_, lean_object* v_r2__1_738_, lean_object* v_r2__3_739_, lean_object* v_r2__b_740_, lean_object* v_t33_741_, lean_object* v_Q12__p_742_, lean_object* v_isMod_743_){
_start:
{
uint8_t v_isMod_boxed_744_; uint8_t v_res_745_; lean_object* v_r_746_; 
v_isMod_boxed_744_ = lean_unbox(v_isMod_743_);
v_res_745_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode03(v_c_735_, v_D13_736_, v_D23_737_, v_r2__1_738_, v_r2__3_739_, v_r2__b_740_, v_t33_741_, v_Q12__p_742_, v_isMod_boxed_744_);
lean_dec_ref(v_Q12__p_742_);
lean_dec_ref(v_t33_741_);
lean_dec_ref(v_r2__b_740_);
lean_dec_ref(v_r2__3_739_);
lean_dec_ref(v_r2__1_738_);
lean_dec_ref(v_D23_737_);
lean_dec_ref(v_D13_736_);
lean_dec_ref(v_c_735_);
v_r_746_ = lean_box(v_res_745_);
return v_r_746_;
}
}
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode14(lean_object* v_c_747_, lean_object* v_D13_748_, lean_object* v_D23_749_, lean_object* v_r2__1_750_, lean_object* v_r2__2_751_, lean_object* v_r2__2p_752_, lean_object* v_r2__3p_753_, lean_object* v_r2__b_754_, lean_object* v_m23p_755_, lean_object* v_c13__d12_756_, lean_object* v_Q12__p_757_, uint8_t v_isMod_758_){
_start:
{
lean_object* v_M2_759_; lean_object* v_00x22s34_760_; lean_object* v_hX12_761_; lean_object* v_hX13_762_; lean_object* v_hX23_763_; lean_object* v_P2_764_; lean_object* v_D12_765_; lean_object* v_rq_766_; lean_object* v_p3__p_767_; lean_object* v_G1_768_; lean_object* v_C12__p_769_; lean_object* v_M2rq_770_; lean_object* v_diff13T__p_771_; lean_object* v_00x24s38W4M4_772_; lean_object* v_hX12__3_773_; lean_object* v_D12__5_774_; lean_object* v_m23_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v_m1b_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v_m2b_781_; lean_object* v_c12__p_782_; lean_object* v_c12__0_783_; lean_object* v_c13__0_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v_cT__0_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v_cT22_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v_partM_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v_partG_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v_P23__p_806_; 
v_M2_759_ = lean_ctor_get(v_c_747_, 8);
v_00x22s34_760_ = lean_ctor_get(v_c_747_, 13);
v_hX12_761_ = lean_ctor_get(v_c_747_, 14);
v_hX13_762_ = lean_ctor_get(v_c_747_, 15);
v_hX23_763_ = lean_ctor_get(v_c_747_, 16);
v_P2_764_ = lean_ctor_get(v_c_747_, 20);
v_D12_765_ = lean_ctor_get(v_c_747_, 23);
v_rq_766_ = lean_ctor_get(v_c_747_, 24);
v_p3__p_767_ = lean_ctor_get(v_c_747_, 26);
v_G1_768_ = lean_ctor_get(v_c_747_, 29);
v_C12__p_769_ = lean_ctor_get(v_c_747_, 32);
v_M2rq_770_ = lean_ctor_get(v_c_747_, 34);
v_diff13T__p_771_ = lean_ctor_get(v_c_747_, 37);
v_00x24s38W4M4_772_ = lean_ctor_get(v_c_747_, 39);
v_hX12__3_773_ = lean_ctor_get(v_c_747_, 40);
v_D12__5_774_ = lean_ctor_get(v_c_747_, 42);
v_m23_775_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_P2_764_, v_m23p_755_);
v___x_776_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX12_761_, v_r2__b_754_);
v___x_777_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x22s34_760_, v_r2__1_750_);
v_m1b_778_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_776_, v___x_777_);
lean_dec_ref(v___x_777_);
lean_dec_ref(v___x_776_);
v___x_779_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX13_762_, v_r2__b_754_);
v___x_780_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x22s34_760_, v_r2__2_751_);
v_m2b_781_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_779_, v___x_780_);
lean_dec_ref(v___x_780_);
lean_dec_ref(v___x_779_);
v_c12__p_782_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_C12__p_769_, v_D13_748_);
v_c12__0_783_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_c12__p_782_, v_P2_764_);
v_c13__0_784_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_c13__d12_756_, v_D12_765_);
v___x_785_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x22s34_760_, v_M2rq_770_);
v___x_786_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_785_, v_D12_765_);
lean_dec_ref(v___x_785_);
v_cT__0_787_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_786_, v_D13_748_);
lean_dec_ref(v___x_786_);
v___x_788_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_cT__0_787_, v_r2__2p_752_);
lean_dec_ref(v_cT__0_787_);
v___x_789_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_c13__0_784_, v_r2__3p_753_);
v_cT22_790_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_788_, v___x_789_);
lean_dec_ref(v___x_789_);
lean_dec_ref(v___x_788_);
v___x_791_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_c12__p_782_, v_m23_775_);
lean_dec_ref(v_m23_775_);
lean_dec_ref(v_c12__p_782_);
v___x_792_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_diff13T__p_771_, v_r2__1_750_);
v___x_793_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kAdd(v___x_791_, v___x_792_);
lean_dec_ref(v___x_792_);
lean_dec_ref(v___x_791_);
v___x_794_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX12_761_, v_cT22_790_);
v___x_795_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kAdd(v___x_793_, v___x_794_);
lean_dec_ref(v___x_794_);
lean_dec_ref(v___x_793_);
v___x_796_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_c12__0_783_, v_m2b_781_);
lean_dec_ref(v_m2b_781_);
lean_dec_ref(v_c12__0_783_);
v___x_797_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_c13__0_784_, v_m1b_778_);
lean_dec_ref(v_m1b_778_);
lean_dec_ref(v_c13__0_784_);
v___x_798_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_796_, v___x_797_);
lean_dec_ref(v___x_797_);
lean_dec_ref(v___x_796_);
v___x_799_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_p3__p_767_, v___x_798_);
lean_dec_ref(v___x_798_);
v_partM_800_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_795_, v___x_799_);
lean_dec_ref(v___x_799_);
lean_dec_ref(v___x_795_);
v___x_801_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_diff13T__p_771_, v_r2__b_754_);
v___x_802_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x22s34_760_, v_cT22_790_);
lean_dec_ref(v_cT22_790_);
v_partG_803_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kAdd(v___x_801_, v___x_802_);
lean_dec_ref(v___x_802_);
lean_dec_ref(v___x_801_);
v___x_804_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_M2_759_, v_partM_800_);
lean_dec_ref(v_partM_800_);
v___x_805_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_G1_768_, v_partG_803_);
lean_dec_ref(v_partG_803_);
v_P23__p_806_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kAdd(v___x_804_, v___x_805_);
lean_dec_ref(v___x_805_);
lean_dec_ref(v___x_804_);
if (v_isMod_758_ == 0)
{
lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v_K12__13_811_; lean_object* v_K12__23_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v_K23__23_816_; lean_object* v_d1223_817_; uint8_t v_ok_818_; 
v___x_807_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_rq_766_, v_rq_766_);
v___x_808_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_807_, v_hX12__3_773_);
lean_dec_ref(v___x_807_);
v___x_809_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_808_, v_D12__5_774_);
lean_dec_ref(v___x_808_);
v___x_810_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_Q12__p_757_, v_Q12__p_757_);
v_K12__13_811_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_809_, v___x_810_);
lean_dec_ref(v___x_810_);
lean_dec_ref(v___x_809_);
v_K12__23_812_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x24s38W4M4_772_, v_K12__13_811_);
lean_dec_ref(v_K12__13_811_);
v___x_813_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kPow5(v_D23_749_);
v___x_814_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX23_763_, v___x_813_);
lean_dec_ref(v___x_813_);
v___x_815_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_P23__p_806_, v_P23__p_806_);
lean_dec_ref(v_P23__p_806_);
v_K23__23_816_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_814_, v___x_815_);
lean_dec_ref(v___x_815_);
lean_dec_ref(v___x_814_);
v_d1223_817_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v_K12__23_812_, v_K23__23_816_);
lean_dec_ref(v_K23__23_816_);
lean_dec_ref(v_K12__23_812_);
v_ok_818_ = lean_ctor_get_uint8(v_d1223_817_, sizeof(void*)*6);
if (v_ok_818_ == 0)
{
lean_dec_ref(v_d1223_817_);
return v_isMod_758_;
}
else
{
uint8_t v___x_819_; 
v___x_819_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kNz(v_d1223_817_);
lean_dec_ref(v_d1223_817_);
return v___x_819_;
}
}
else
{
uint8_t v_ok_820_; 
v_ok_820_ = lean_ctor_get_uint8(v_00x24s38W4M4_772_, sizeof(void*)*6);
if (v_ok_820_ == 0)
{
lean_dec_ref(v_P23__p_806_);
return v_ok_820_;
}
else
{
uint8_t v_ok_821_; 
v_ok_821_ = lean_ctor_get_uint8(v_rq_766_, sizeof(void*)*6);
if (v_ok_821_ == 0)
{
lean_dec_ref(v_P23__p_806_);
return v_ok_821_;
}
else
{
uint8_t v_ok_822_; 
v_ok_822_ = lean_ctor_get_uint8(v_hX12_761_, sizeof(void*)*6);
if (v_ok_822_ == 0)
{
lean_dec_ref(v_P23__p_806_);
return v_ok_822_;
}
else
{
uint8_t v_ok_823_; 
v_ok_823_ = lean_ctor_get_uint8(v_D12_765_, sizeof(void*)*6);
if (v_ok_823_ == 0)
{
lean_dec_ref(v_P23__p_806_);
return v_ok_823_;
}
else
{
uint8_t v_ok_824_; 
v_ok_824_ = lean_ctor_get_uint8(v_Q12__p_757_, sizeof(void*)*6);
if (v_ok_824_ == 0)
{
lean_dec_ref(v_P23__p_806_);
return v_ok_824_;
}
else
{
uint8_t v_ok_825_; 
v_ok_825_ = lean_ctor_get_uint8(v_hX23_763_, sizeof(void*)*6);
if (v_ok_825_ == 0)
{
lean_dec_ref(v_P23__p_806_);
return v_ok_825_;
}
else
{
uint8_t v_ok_826_; 
v_ok_826_ = lean_ctor_get_uint8(v_D23_749_, sizeof(void*)*6);
if (v_ok_826_ == 0)
{
lean_dec_ref(v_P23__p_806_);
return v_ok_826_;
}
else
{
uint8_t v_ok_827_; 
v_ok_827_ = lean_ctor_get_uint8(v_P23__p_806_, sizeof(void*)*6);
if (v_ok_827_ == 0)
{
lean_dec_ref(v_P23__p_806_);
return v_ok_827_;
}
else
{
lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v_k12__lo_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v_k12__hi_852_; lean_object* v___x_853_; lean_object* v_k1223__lo_854_; lean_object* v___x_855_; lean_object* v_k1223__hi_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v_k23__lo_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v_k23__hi_870_; uint8_t v___x_871_; 
v___x_828_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_rq_766_);
v___x_829_ = lean_unsigned_to_nat(2u);
v___x_830_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powLo(v___x_828_, v___x_829_);
lean_dec(v___x_828_);
v___x_831_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_hX12_761_);
v___x_832_ = lean_unsigned_to_nat(3u);
v___x_833_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powLo(v___x_831_, v___x_832_);
lean_dec(v___x_831_);
v___x_834_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulLo(v___x_830_, v___x_833_);
lean_dec(v___x_833_);
lean_dec(v___x_830_);
v___x_835_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_D12_765_);
v___x_836_ = lean_unsigned_to_nat(5u);
v___x_837_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powLo(v___x_835_, v___x_836_);
lean_dec(v___x_835_);
v___x_838_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulLo(v___x_834_, v___x_837_);
lean_dec(v___x_837_);
lean_dec(v___x_834_);
v___x_839_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_Q12__p_757_);
v___x_840_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powLo(v___x_839_, v___x_829_);
lean_dec(v___x_839_);
v_k12__lo_841_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulLo(v___x_838_, v___x_840_);
lean_dec(v___x_840_);
lean_dec(v___x_838_);
v___x_842_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_rq_766_);
v___x_843_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powHi(v___x_842_, v___x_829_);
lean_dec(v___x_842_);
v___x_844_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_hX12_761_);
v___x_845_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powHi(v___x_844_, v___x_832_);
lean_dec(v___x_844_);
v___x_846_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulHi(v___x_843_, v___x_845_);
lean_dec(v___x_845_);
lean_dec(v___x_843_);
v___x_847_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_D12_765_);
v___x_848_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powHi(v___x_847_, v___x_836_);
lean_dec(v___x_847_);
v___x_849_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulHi(v___x_846_, v___x_848_);
lean_dec(v___x_848_);
lean_dec(v___x_846_);
v___x_850_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_Q12__p_757_);
v___x_851_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powHi(v___x_850_, v___x_829_);
lean_dec(v___x_850_);
v_k12__hi_852_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulHi(v___x_849_, v___x_851_);
lean_dec(v___x_851_);
lean_dec(v___x_849_);
v___x_853_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_00x24s38W4M4_772_);
v_k1223__lo_854_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulLo(v___x_853_, v_k12__lo_841_);
lean_dec(v_k12__lo_841_);
lean_dec(v___x_853_);
v___x_855_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_00x24s38W4M4_772_);
v_k1223__hi_856_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulHi(v___x_855_, v_k12__hi_852_);
lean_dec(v_k12__hi_852_);
lean_dec(v___x_855_);
v___x_857_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_hX23_763_);
v___x_858_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_D23_749_);
v___x_859_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powLo(v___x_858_, v___x_836_);
lean_dec(v___x_858_);
v___x_860_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulLo(v___x_857_, v___x_859_);
lean_dec(v___x_859_);
lean_dec(v___x_857_);
v___x_861_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_P23__p_806_);
v___x_862_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powLo(v___x_861_, v___x_829_);
lean_dec(v___x_861_);
v_k23__lo_863_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulLo(v___x_860_, v___x_862_);
lean_dec(v___x_862_);
lean_dec(v___x_860_);
v___x_864_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_hX23_763_);
v___x_865_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_D23_749_);
v___x_866_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powHi(v___x_865_, v___x_836_);
lean_dec(v___x_865_);
v___x_867_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulHi(v___x_864_, v___x_866_);
lean_dec(v___x_866_);
lean_dec(v___x_864_);
v___x_868_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_P23__p_806_);
lean_dec_ref(v_P23__p_806_);
v___x_869_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powHi(v___x_868_, v___x_829_);
lean_dec(v___x_868_);
v_k23__hi_870_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulHi(v___x_867_, v___x_869_);
lean_dec(v___x_869_);
lean_dec(v___x_867_);
v___x_871_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_kModNeq(v_k1223__lo_854_, v_k1223__hi_856_, v_k23__lo_863_, v_k23__hi_870_);
lean_dec(v_k23__hi_870_);
lean_dec(v_k23__lo_863_);
lean_dec(v_k1223__hi_856_);
lean_dec(v_k1223__lo_854_);
return v___x_871_;
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode14___boxed(lean_object* v_c_872_, lean_object* v_D13_873_, lean_object* v_D23_874_, lean_object* v_r2__1_875_, lean_object* v_r2__2_876_, lean_object* v_r2__2p_877_, lean_object* v_r2__3p_878_, lean_object* v_r2__b_879_, lean_object* v_m23p_880_, lean_object* v_c13__d12_881_, lean_object* v_Q12__p_882_, lean_object* v_isMod_883_){
_start:
{
uint8_t v_isMod_boxed_884_; uint8_t v_res_885_; lean_object* v_r_886_; 
v_isMod_boxed_884_ = lean_unbox(v_isMod_883_);
v_res_885_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode14(v_c_872_, v_D13_873_, v_D23_874_, v_r2__1_875_, v_r2__2_876_, v_r2__2p_877_, v_r2__3p_878_, v_r2__b_879_, v_m23p_880_, v_c13__d12_881_, v_Q12__p_882_, v_isMod_boxed_884_);
lean_dec_ref(v_Q12__p_882_);
lean_dec_ref(v_c13__d12_881_);
lean_dec_ref(v_m23p_880_);
lean_dec_ref(v_r2__b_879_);
lean_dec_ref(v_r2__3p_878_);
lean_dec_ref(v_r2__2p_877_);
lean_dec_ref(v_r2__2_876_);
lean_dec_ref(v_r2__1_875_);
lean_dec_ref(v_D23_874_);
lean_dec_ref(v_D13_873_);
lean_dec_ref(v_c_872_);
v_r_886_ = lean_box(v_res_885_);
return v_r_886_;
}
}
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode25(lean_object* v_c_887_, lean_object* v_D13_888_, lean_object* v_D23_889_, lean_object* v_r2__1_890_, lean_object* v_r2__2_891_, lean_object* v_r2__2p_892_, lean_object* v_r2__3_893_, lean_object* v_r2__3p_894_, lean_object* v_r2__b_895_, lean_object* v_m23p_896_, lean_object* v_c13__d12_897_, lean_object* v_t33_898_, uint8_t v_isMod_899_){
_start:
{
lean_object* v_M2_900_; lean_object* v_00x22s34_901_; lean_object* v_hX12_902_; lean_object* v_hX13_903_; lean_object* v_hX23_904_; lean_object* v_P_905_; lean_object* v_P2_906_; lean_object* v_D12_907_; lean_object* v_p3__p_908_; lean_object* v_G1_909_; lean_object* v_C12__p_910_; lean_object* v_C12_911_; lean_object* v_M2rq_912_; lean_object* v_P2M2_913_; lean_object* v_diff13T__p_914_; lean_object* v_s36W2_915_; lean_object* v_00x24s38W4M4_916_; lean_object* v_hX13__3_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v_m13_920_; lean_object* v_m23_921_; lean_object* v___x_922_; lean_object* v_m1b_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v_m2b_926_; lean_object* v_m3b_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v_r31__d13_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v_Q13_939_; lean_object* v_c12__p_940_; lean_object* v_c12__0_941_; lean_object* v_c13__0_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v_cT__0_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v_cT22_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v_partM_958_; lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v_partG_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v_P23__p_964_; 
v_M2_900_ = lean_ctor_get(v_c_887_, 8);
v_00x22s34_901_ = lean_ctor_get(v_c_887_, 13);
v_hX12_902_ = lean_ctor_get(v_c_887_, 14);
v_hX13_903_ = lean_ctor_get(v_c_887_, 15);
v_hX23_904_ = lean_ctor_get(v_c_887_, 16);
v_P_905_ = lean_ctor_get(v_c_887_, 19);
v_P2_906_ = lean_ctor_get(v_c_887_, 20);
v_D12_907_ = lean_ctor_get(v_c_887_, 23);
v_p3__p_908_ = lean_ctor_get(v_c_887_, 26);
v_G1_909_ = lean_ctor_get(v_c_887_, 29);
v_C12__p_910_ = lean_ctor_get(v_c_887_, 32);
v_C12_911_ = lean_ctor_get(v_c_887_, 33);
v_M2rq_912_ = lean_ctor_get(v_c_887_, 34);
v_P2M2_913_ = lean_ctor_get(v_c_887_, 35);
v_diff13T__p_914_ = lean_ctor_get(v_c_887_, 37);
v_s36W2_915_ = lean_ctor_get(v_c_887_, 38);
v_00x24s38W4M4_916_ = lean_ctor_get(v_c_887_, 39);
v_hX13__3_917_ = lean_ctor_get(v_c_887_, 43);
v___x_918_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX12_902_, v_r2__3_893_);
v___x_919_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x22s34_901_, v_r2__1_890_);
v_m13_920_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_918_, v___x_919_);
lean_dec_ref(v___x_918_);
v_m23_921_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_P2_906_, v_m23p_896_);
v___x_922_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX12_902_, v_r2__b_895_);
v_m1b_923_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_922_, v___x_919_);
lean_dec_ref(v___x_919_);
lean_dec_ref(v___x_922_);
v___x_924_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX13_903_, v_r2__b_895_);
v___x_925_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x22s34_901_, v_r2__2_891_);
v_m2b_926_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_924_, v___x_925_);
lean_dec_ref(v___x_925_);
lean_dec_ref(v___x_924_);
v_m3b_927_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v_r2__b_895_, v_r2__3_893_);
v___x_928_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_C12_911_, v_D23_889_);
v___x_929_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x22s34_901_, v_G1_909_);
v___x_930_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_929_, v_P2_906_);
lean_dec_ref(v___x_929_);
v___x_931_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_930_, v_D12_907_);
lean_dec_ref(v___x_930_);
v_r31__d13_932_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kAdd(v___x_928_, v___x_931_);
lean_dec_ref(v___x_931_);
lean_dec_ref(v___x_928_);
v___x_933_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_t33_898_, v_D12_907_);
v___x_934_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_933_, v_m1b_923_);
lean_dec_ref(v___x_933_);
v___x_935_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_r31__d13_932_, v_m3b_927_);
lean_dec_ref(v_m3b_927_);
lean_dec_ref(v_r31__d13_932_);
v___x_936_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_P2M2_913_, v_D12_907_);
v___x_937_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_936_, v_m13_920_);
lean_dec_ref(v_m13_920_);
lean_dec_ref(v___x_936_);
v___x_938_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_935_, v___x_937_);
lean_dec_ref(v___x_937_);
lean_dec_ref(v___x_935_);
v_Q13_939_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_934_, v___x_938_);
lean_dec_ref(v___x_938_);
lean_dec_ref(v___x_934_);
v_c12__p_940_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_C12__p_910_, v_D13_888_);
v_c12__0_941_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_c12__p_940_, v_P2_906_);
v_c13__0_942_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_c13__d12_897_, v_D12_907_);
v___x_943_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x22s34_901_, v_M2rq_912_);
v___x_944_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_943_, v_D12_907_);
lean_dec_ref(v___x_943_);
v_cT__0_945_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_944_, v_D13_888_);
lean_dec_ref(v___x_944_);
v___x_946_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_cT__0_945_, v_r2__2p_892_);
lean_dec_ref(v_cT__0_945_);
v___x_947_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_c13__0_942_, v_r2__3p_894_);
v_cT22_948_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_946_, v___x_947_);
lean_dec_ref(v___x_947_);
lean_dec_ref(v___x_946_);
v___x_949_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_c12__p_940_, v_m23_921_);
lean_dec_ref(v_m23_921_);
lean_dec_ref(v_c12__p_940_);
v___x_950_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_diff13T__p_914_, v_r2__1_890_);
v___x_951_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kAdd(v___x_949_, v___x_950_);
lean_dec_ref(v___x_950_);
lean_dec_ref(v___x_949_);
v___x_952_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX12_902_, v_cT22_948_);
v___x_953_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kAdd(v___x_951_, v___x_952_);
lean_dec_ref(v___x_952_);
lean_dec_ref(v___x_951_);
v___x_954_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_c12__0_941_, v_m2b_926_);
lean_dec_ref(v_m2b_926_);
lean_dec_ref(v_c12__0_941_);
v___x_955_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_c13__0_942_, v_m1b_923_);
lean_dec_ref(v_m1b_923_);
lean_dec_ref(v_c13__0_942_);
v___x_956_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_954_, v___x_955_);
lean_dec_ref(v___x_955_);
lean_dec_ref(v___x_954_);
v___x_957_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_p3__p_908_, v___x_956_);
lean_dec_ref(v___x_956_);
v_partM_958_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_953_, v___x_957_);
lean_dec_ref(v___x_957_);
lean_dec_ref(v___x_953_);
v___x_959_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_diff13T__p_914_, v_r2__b_895_);
v___x_960_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x22s34_901_, v_cT22_948_);
lean_dec_ref(v_cT22_948_);
v_partG_961_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kAdd(v___x_959_, v___x_960_);
lean_dec_ref(v___x_960_);
lean_dec_ref(v___x_959_);
v___x_962_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_M2_900_, v_partM_958_);
lean_dec_ref(v_partM_958_);
v___x_963_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_G1_909_, v_partG_961_);
lean_dec_ref(v_partG_961_);
v_P23__p_964_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kAdd(v___x_962_, v___x_963_);
lean_dec_ref(v___x_963_);
lean_dec_ref(v___x_962_);
if (v_isMod_899_ == 0)
{
lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v_K13__13_970_; lean_object* v_K13__23_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v_K23__23_975_; lean_object* v_d1323_976_; uint8_t v_ok_977_; 
v___x_965_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_s36W2_915_, v_hX13__3_917_);
v___x_966_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_965_, v_P2_906_);
lean_dec_ref(v___x_965_);
v___x_967_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kPow5(v_D13_888_);
v___x_968_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_966_, v___x_967_);
lean_dec_ref(v___x_967_);
lean_dec_ref(v___x_966_);
v___x_969_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_Q13_939_, v_Q13_939_);
lean_dec_ref(v_Q13_939_);
v_K13__13_970_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_968_, v___x_969_);
lean_dec_ref(v___x_969_);
lean_dec_ref(v___x_968_);
v_K13__23_971_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x24s38W4M4_916_, v_K13__13_970_);
lean_dec_ref(v_K13__13_970_);
v___x_972_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kPow5(v_D23_889_);
v___x_973_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX23_904_, v___x_972_);
lean_dec_ref(v___x_972_);
v___x_974_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_P23__p_964_, v_P23__p_964_);
lean_dec_ref(v_P23__p_964_);
v_K23__23_975_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_973_, v___x_974_);
lean_dec_ref(v___x_974_);
lean_dec_ref(v___x_973_);
v_d1323_976_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v_K13__23_971_, v_K23__23_975_);
lean_dec_ref(v_K23__23_975_);
lean_dec_ref(v_K13__23_971_);
v_ok_977_ = lean_ctor_get_uint8(v_d1323_976_, sizeof(void*)*6);
if (v_ok_977_ == 0)
{
lean_dec_ref(v_d1323_976_);
return v_isMod_899_;
}
else
{
uint8_t v___x_978_; 
v___x_978_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kNz(v_d1323_976_);
lean_dec_ref(v_d1323_976_);
return v___x_978_;
}
}
else
{
uint8_t v_ok_979_; 
v_ok_979_ = lean_ctor_get_uint8(v_00x24s38W4M4_916_, sizeof(void*)*6);
if (v_ok_979_ == 0)
{
lean_dec_ref(v_P23__p_964_);
lean_dec_ref(v_Q13_939_);
return v_ok_979_;
}
else
{
uint8_t v_ok_980_; 
v_ok_980_ = lean_ctor_get_uint8(v_s36W2_915_, sizeof(void*)*6);
if (v_ok_980_ == 0)
{
lean_dec_ref(v_P23__p_964_);
lean_dec_ref(v_Q13_939_);
return v_ok_980_;
}
else
{
uint8_t v_ok_981_; 
v_ok_981_ = lean_ctor_get_uint8(v_hX13_903_, sizeof(void*)*6);
if (v_ok_981_ == 0)
{
lean_dec_ref(v_P23__p_964_);
lean_dec_ref(v_Q13_939_);
return v_ok_981_;
}
else
{
uint8_t v_ok_982_; 
v_ok_982_ = lean_ctor_get_uint8(v_P_905_, sizeof(void*)*6);
if (v_ok_982_ == 0)
{
lean_dec_ref(v_P23__p_964_);
lean_dec_ref(v_Q13_939_);
return v_ok_982_;
}
else
{
uint8_t v_ok_983_; 
v_ok_983_ = lean_ctor_get_uint8(v_D13_888_, sizeof(void*)*6);
if (v_ok_983_ == 0)
{
lean_dec_ref(v_P23__p_964_);
lean_dec_ref(v_Q13_939_);
return v_ok_983_;
}
else
{
uint8_t v_ok_984_; 
v_ok_984_ = lean_ctor_get_uint8(v_Q13_939_, sizeof(void*)*6);
if (v_ok_984_ == 0)
{
lean_dec_ref(v_P23__p_964_);
lean_dec_ref(v_Q13_939_);
return v_ok_984_;
}
else
{
uint8_t v_ok_985_; 
v_ok_985_ = lean_ctor_get_uint8(v_hX23_904_, sizeof(void*)*6);
if (v_ok_985_ == 0)
{
lean_dec_ref(v_P23__p_964_);
lean_dec_ref(v_Q13_939_);
return v_ok_985_;
}
else
{
uint8_t v_ok_986_; 
v_ok_986_ = lean_ctor_get_uint8(v_D23_889_, sizeof(void*)*6);
if (v_ok_986_ == 0)
{
lean_dec_ref(v_P23__p_964_);
lean_dec_ref(v_Q13_939_);
return v_ok_986_;
}
else
{
uint8_t v_ok_987_; 
v_ok_987_ = lean_ctor_get_uint8(v_P23__p_964_, sizeof(void*)*6);
if (v_ok_987_ == 0)
{
lean_dec_ref(v_P23__p_964_);
lean_dec_ref(v_Q13_939_);
return v_ok_987_;
}
else
{
lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v_k13__lo_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v_k13__hi_1016_; lean_object* v___x_1017_; lean_object* v_k1323__lo_1018_; lean_object* v___x_1019_; lean_object* v_k1323__hi_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v_k23__lo_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v_k23__hi_1034_; uint8_t v___x_1035_; 
v___x_988_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_s36W2_915_);
v___x_989_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_hX13_903_);
v___x_990_ = lean_unsigned_to_nat(3u);
v___x_991_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powLo(v___x_989_, v___x_990_);
lean_dec(v___x_989_);
v___x_992_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulLo(v___x_988_, v___x_991_);
lean_dec(v___x_991_);
lean_dec(v___x_988_);
v___x_993_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_P_905_);
v___x_994_ = lean_unsigned_to_nat(2u);
v___x_995_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powLo(v___x_993_, v___x_994_);
lean_dec(v___x_993_);
v___x_996_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulLo(v___x_992_, v___x_995_);
lean_dec(v___x_995_);
lean_dec(v___x_992_);
v___x_997_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_D13_888_);
v___x_998_ = lean_unsigned_to_nat(5u);
v___x_999_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powLo(v___x_997_, v___x_998_);
lean_dec(v___x_997_);
v___x_1000_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulLo(v___x_996_, v___x_999_);
lean_dec(v___x_999_);
lean_dec(v___x_996_);
v___x_1001_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_Q13_939_);
v___x_1002_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powLo(v___x_1001_, v___x_994_);
lean_dec(v___x_1001_);
v_k13__lo_1003_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulLo(v___x_1000_, v___x_1002_);
lean_dec(v___x_1002_);
lean_dec(v___x_1000_);
v___x_1004_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_s36W2_915_);
v___x_1005_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_hX13_903_);
v___x_1006_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powHi(v___x_1005_, v___x_990_);
lean_dec(v___x_1005_);
v___x_1007_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulHi(v___x_1004_, v___x_1006_);
lean_dec(v___x_1006_);
lean_dec(v___x_1004_);
v___x_1008_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_P_905_);
v___x_1009_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powHi(v___x_1008_, v___x_994_);
lean_dec(v___x_1008_);
v___x_1010_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulHi(v___x_1007_, v___x_1009_);
lean_dec(v___x_1009_);
lean_dec(v___x_1007_);
v___x_1011_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_D13_888_);
v___x_1012_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powHi(v___x_1011_, v___x_998_);
lean_dec(v___x_1011_);
v___x_1013_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulHi(v___x_1010_, v___x_1012_);
lean_dec(v___x_1012_);
lean_dec(v___x_1010_);
v___x_1014_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_Q13_939_);
lean_dec_ref(v_Q13_939_);
v___x_1015_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powHi(v___x_1014_, v___x_994_);
lean_dec(v___x_1014_);
v_k13__hi_1016_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulHi(v___x_1013_, v___x_1015_);
lean_dec(v___x_1015_);
lean_dec(v___x_1013_);
v___x_1017_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_00x24s38W4M4_916_);
v_k1323__lo_1018_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulLo(v___x_1017_, v_k13__lo_1003_);
lean_dec(v_k13__lo_1003_);
lean_dec(v___x_1017_);
v___x_1019_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_00x24s38W4M4_916_);
v_k1323__hi_1020_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulHi(v___x_1019_, v_k13__hi_1016_);
lean_dec(v_k13__hi_1016_);
lean_dec(v___x_1019_);
v___x_1021_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_hX23_904_);
v___x_1022_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_D23_889_);
v___x_1023_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powLo(v___x_1022_, v___x_998_);
lean_dec(v___x_1022_);
v___x_1024_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulLo(v___x_1021_, v___x_1023_);
lean_dec(v___x_1023_);
lean_dec(v___x_1021_);
v___x_1025_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kLo(v_P23__p_964_);
v___x_1026_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powLo(v___x_1025_, v___x_994_);
lean_dec(v___x_1025_);
v_k23__lo_1027_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulLo(v___x_1024_, v___x_1026_);
lean_dec(v___x_1026_);
lean_dec(v___x_1024_);
v___x_1028_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_hX23_904_);
v___x_1029_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_D23_889_);
v___x_1030_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powHi(v___x_1029_, v___x_998_);
lean_dec(v___x_1029_);
v___x_1031_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulHi(v___x_1028_, v___x_1030_);
lean_dec(v___x_1030_);
lean_dec(v___x_1028_);
v___x_1032_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kHi(v_P23__p_964_);
lean_dec_ref(v_P23__p_964_);
v___x_1033_ = l_Smale6AllMasses_CaseIpB2_KronTM2_powHi(v___x_1032_, v___x_994_);
lean_dec(v___x_1032_);
v_k23__hi_1034_ = l_Smale6AllMasses_CaseIpB2_KronTM2_mulHi(v___x_1031_, v___x_1033_);
lean_dec(v___x_1033_);
lean_dec(v___x_1031_);
v___x_1035_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_kModNeq(v_k1323__lo_1018_, v_k1323__hi_1020_, v_k23__lo_1027_, v_k23__hi_1034_);
lean_dec(v_k23__hi_1034_);
lean_dec(v_k23__lo_1027_);
lean_dec(v_k1323__hi_1020_);
lean_dec(v_k1323__lo_1018_);
return v___x_1035_;
}
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode25___boxed(lean_object* v_c_1036_, lean_object* v_D13_1037_, lean_object* v_D23_1038_, lean_object* v_r2__1_1039_, lean_object* v_r2__2_1040_, lean_object* v_r2__2p_1041_, lean_object* v_r2__3_1042_, lean_object* v_r2__3p_1043_, lean_object* v_r2__b_1044_, lean_object* v_m23p_1045_, lean_object* v_c13__d12_1046_, lean_object* v_t33_1047_, lean_object* v_isMod_1048_){
_start:
{
uint8_t v_isMod_boxed_1049_; uint8_t v_res_1050_; lean_object* v_r_1051_; 
v_isMod_boxed_1049_ = lean_unbox(v_isMod_1048_);
v_res_1050_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode25(v_c_1036_, v_D13_1037_, v_D23_1038_, v_r2__1_1039_, v_r2__2_1040_, v_r2__2p_1041_, v_r2__3_1042_, v_r2__3p_1043_, v_r2__b_1044_, v_m23p_1045_, v_c13__d12_1046_, v_t33_1047_, v_isMod_boxed_1049_);
lean_dec_ref(v_t33_1047_);
lean_dec_ref(v_c13__d12_1046_);
lean_dec_ref(v_m23p_1045_);
lean_dec_ref(v_r2__b_1044_);
lean_dec_ref(v_r2__3p_1043_);
lean_dec_ref(v_r2__3_1042_);
lean_dec_ref(v_r2__2p_1041_);
lean_dec_ref(v_r2__2_1040_);
lean_dec_ref(v_r2__1_1039_);
lean_dec_ref(v_D23_1038_);
lean_dec_ref(v_D13_1037_);
lean_dec_ref(v_c_1036_);
v_r_1051_ = lean_box(v_res_1050_);
return v_r_1051_;
}
}
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBranch(lean_object* v_c_1052_, lean_object* v_Q_1053_, lean_object* v_mode_1054_, lean_object* v_trad_1055_){
_start:
{
lean_object* v_s3__2_1056_; lean_object* v_M2_1057_; lean_object* v_M3_1058_; lean_object* v_a23_1059_; lean_object* v_00x22s34_1060_; lean_object* v_hX13_1061_; lean_object* v_msum_1062_; lean_object* v_one__p__s32_1063_; lean_object* v_P_1064_; lean_object* v_P2_1065_; lean_object* v_D12_1066_; lean_object* v_rq_1067_; lean_object* v_s33W_1068_; lean_object* v_p3_1069_; lean_object* v_u3x3__P_1070_; lean_object* v_M2hX13_1071_; lean_object* v_M2rq_1072_; lean_object* v_P2M2_1073_; lean_object* v_P2M2p3_1074_; lean_object* v_s32W2_1075_; lean_object* v_Q2_1076_; lean_object* v___x_1077_; lean_object* v_D13_1078_; lean_object* v_D23_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v_r2__1_1082_; lean_object* v___x_1083_; lean_object* v_r2__2p_1084_; lean_object* v_r2__2_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v_r2__3p_1090_; lean_object* v_r2__3_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v_r2__b_1095_; lean_object* v___x_1096_; uint8_t v___x_1097_; 
v_s3__2_1056_ = lean_ctor_get(v_c_1052_, 0);
v_M2_1057_ = lean_ctor_get(v_c_1052_, 8);
v_M3_1058_ = lean_ctor_get(v_c_1052_, 9);
v_a23_1059_ = lean_ctor_get(v_c_1052_, 11);
v_00x22s34_1060_ = lean_ctor_get(v_c_1052_, 13);
v_hX13_1061_ = lean_ctor_get(v_c_1052_, 15);
v_msum_1062_ = lean_ctor_get(v_c_1052_, 17);
v_one__p__s32_1063_ = lean_ctor_get(v_c_1052_, 18);
v_P_1064_ = lean_ctor_get(v_c_1052_, 19);
v_P2_1065_ = lean_ctor_get(v_c_1052_, 20);
v_D12_1066_ = lean_ctor_get(v_c_1052_, 23);
v_rq_1067_ = lean_ctor_get(v_c_1052_, 24);
v_s33W_1068_ = lean_ctor_get(v_c_1052_, 25);
v_p3_1069_ = lean_ctor_get(v_c_1052_, 27);
v_u3x3__P_1070_ = lean_ctor_get(v_c_1052_, 28);
v_M2hX13_1071_ = lean_ctor_get(v_c_1052_, 30);
v_M2rq_1072_ = lean_ctor_get(v_c_1052_, 34);
v_P2M2_1073_ = lean_ctor_get(v_c_1052_, 35);
v_P2M2p3_1074_ = lean_ctor_get(v_c_1052_, 36);
v_s32W2_1075_ = lean_ctor_get(v_c_1052_, 44);
v_Q2_1076_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_Q_1053_, v_Q_1053_);
v___x_1077_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kOne;
v_D13_1078_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v_Q2_1076_, v___x_1077_);
v_D23_1079_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v_Q2_1076_, v_P2_1065_);
v___x_1080_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_msum_1062_, v_s32W2_1075_);
v___x_1081_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_1080_, v_D12_1066_);
lean_dec_ref(v___x_1080_);
v_r2__1_1082_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_1081_, v_Q2_1076_);
lean_dec_ref(v___x_1081_);
v___x_1083_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_msum_1062_, v_M2_1057_);
v_r2__2p_1084_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_1083_, v_D13_1078_);
lean_dec_ref(v___x_1083_);
v_r2__2_1085_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_P2_1065_, v_r2__2p_1084_);
v___x_1086_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v_one__p__s32_1063_, v_u3x3__P_1070_);
v___x_1087_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_a23_1059_, v_M3_1058_);
v___x_1088_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_1087_, v_Q_1053_);
lean_dec_ref(v___x_1087_);
v___x_1089_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kAdd(v___x_1086_, v___x_1088_);
lean_dec_ref(v___x_1088_);
lean_dec_ref(v___x_1086_);
v_r2__3p_1090_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_Q2_1076_, v___x_1089_);
lean_dec_ref(v___x_1089_);
v_r2__3_1091_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_P2_1065_, v_r2__3p_1090_);
v___x_1092_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_s3__2_1056_, v_D12_1066_);
v___x_1093_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_1092_, v_Q2_1076_);
lean_dec_ref(v___x_1092_);
v___x_1094_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_P2_1065_, v_D13_1078_);
v_r2__b_1095_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kAdd(v___x_1093_, v___x_1094_);
lean_dec_ref(v___x_1094_);
lean_dec_ref(v___x_1093_);
v___x_1096_ = lean_unsigned_to_nat(7u);
v___x_1097_ = lean_nat_dec_eq(v_mode_1054_, v___x_1096_);
if (v___x_1097_ == 0)
{
lean_object* v___x_1098_; uint8_t v___x_1099_; 
v___x_1098_ = lean_unsigned_to_nat(8u);
v___x_1099_ = lean_nat_dec_eq(v_mode_1054_, v___x_1098_);
if (v___x_1099_ == 0)
{
lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v_c13__d12_1102_; lean_object* v___x_1103_; lean_object* v_t33_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v_m23p_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v_Q12__p_1123_; lean_object* v___x_1124_; uint8_t v___x_1125_; 
lean_dec(v_trad_1055_);
v___x_1100_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_rq_1067_, v_Q2_1076_);
lean_dec_ref(v_Q2_1076_);
v___x_1101_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_1100_, v___x_1077_);
lean_dec_ref(v___x_1100_);
v_c13__d12_1102_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_1101_, v_M2hX13_1071_);
lean_dec_ref(v___x_1101_);
v___x_1103_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_M2rq_1072_, v_D23_1079_);
v_t33_1104_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_1103_, v_P2M2p3_1074_);
lean_dec_ref(v___x_1103_);
v___x_1105_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_hX13_1061_, v_r2__3p_1090_);
v___x_1106_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x22s34_1060_, v_r2__2p_1084_);
v_m23p_1107_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_1105_, v___x_1106_);
lean_dec_ref(v___x_1106_);
lean_dec_ref(v___x_1105_);
v___x_1108_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_s33W_1068_, v_P_1064_);
v___x_1109_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_1108_, v_D23_1079_);
lean_dec_ref(v___x_1108_);
v___x_1110_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_p3_1069_, v_D13_1078_);
v___x_1111_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kAdd(v___x_1109_, v___x_1110_);
lean_dec_ref(v___x_1110_);
lean_dec_ref(v___x_1109_);
v___x_1112_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_M2hX13_1071_, v___x_1111_);
lean_dec_ref(v___x_1111_);
v___x_1113_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_1112_, v_r2__b_1095_);
lean_dec_ref(v___x_1112_);
v___x_1114_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_P2M2_1073_, v_D13_1078_);
v___x_1115_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_1114_, v_m23p_1107_);
lean_dec_ref(v___x_1114_);
v___x_1116_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_1113_, v___x_1115_);
lean_dec_ref(v___x_1115_);
lean_dec_ref(v___x_1113_);
v___x_1117_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_00x22s34_1060_, v_t33_1104_);
v___x_1118_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_1117_, v_D13_1078_);
lean_dec_ref(v___x_1117_);
v___x_1119_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_1118_, v_r2__2p_1084_);
lean_dec_ref(v___x_1118_);
v___x_1120_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kAdd(v___x_1116_, v___x_1119_);
lean_dec_ref(v___x_1119_);
lean_dec_ref(v___x_1116_);
v___x_1121_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v_c13__d12_1102_, v_D23_1079_);
v___x_1122_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMul(v___x_1121_, v_r2__3p_1090_);
lean_dec_ref(v___x_1121_);
v_Q12__p_1123_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kSub(v___x_1120_, v___x_1122_);
lean_dec_ref(v___x_1122_);
lean_dec_ref(v___x_1120_);
v___x_1124_ = lean_unsigned_to_nat(6u);
v___x_1125_ = lean_nat_dec_eq(v_mode_1054_, v___x_1124_);
if (v___x_1125_ == 0)
{
uint8_t v___x_1126_; lean_object* v___x_1127_; uint8_t v___x_1128_; 
v___x_1126_ = 1;
v___x_1127_ = lean_unsigned_to_nat(0u);
v___x_1128_ = lean_nat_dec_eq(v_mode_1054_, v___x_1127_);
if (v___x_1128_ == 0)
{
lean_object* v___x_1129_; uint8_t v___x_1130_; 
v___x_1129_ = lean_unsigned_to_nat(3u);
v___x_1130_ = lean_nat_dec_eq(v_mode_1054_, v___x_1129_);
if (v___x_1130_ == 0)
{
lean_object* v___x_1131_; uint8_t v___x_1132_; 
v___x_1131_ = lean_unsigned_to_nat(1u);
v___x_1132_ = lean_nat_dec_eq(v_mode_1054_, v___x_1131_);
if (v___x_1132_ == 0)
{
lean_object* v___x_1133_; uint8_t v___x_1134_; 
v___x_1133_ = lean_unsigned_to_nat(4u);
v___x_1134_ = lean_nat_dec_eq(v_mode_1054_, v___x_1133_);
if (v___x_1134_ == 0)
{
lean_object* v___x_1135_; uint8_t v___x_1136_; 
lean_dec_ref(v_Q12__p_1123_);
v___x_1135_ = lean_unsigned_to_nat(2u);
v___x_1136_ = lean_nat_dec_eq(v_mode_1054_, v___x_1135_);
if (v___x_1136_ == 0)
{
lean_object* v___x_1137_; uint8_t v___x_1138_; 
v___x_1137_ = lean_unsigned_to_nat(5u);
v___x_1138_ = lean_nat_dec_eq(v_mode_1054_, v___x_1137_);
if (v___x_1138_ == 0)
{
lean_dec_ref(v_m23p_1107_);
lean_dec_ref(v_t33_1104_);
lean_dec_ref(v_c13__d12_1102_);
lean_dec_ref(v_r2__b_1095_);
lean_dec_ref(v_r2__3_1091_);
lean_dec_ref(v_r2__3p_1090_);
lean_dec_ref(v_r2__2_1085_);
lean_dec_ref(v_r2__2p_1084_);
lean_dec_ref(v_r2__1_1082_);
lean_dec_ref(v_D23_1079_);
lean_dec_ref(v_D13_1078_);
return v___x_1138_;
}
else
{
uint8_t v___x_1139_; 
v___x_1139_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode25(v_c_1052_, v_D13_1078_, v_D23_1079_, v_r2__1_1082_, v_r2__2_1085_, v_r2__2p_1084_, v_r2__3_1091_, v_r2__3p_1090_, v_r2__b_1095_, v_m23p_1107_, v_c13__d12_1102_, v_t33_1104_, v___x_1136_);
lean_dec_ref(v_t33_1104_);
lean_dec_ref(v_c13__d12_1102_);
lean_dec_ref(v_m23p_1107_);
lean_dec_ref(v_r2__b_1095_);
lean_dec_ref(v_r2__3p_1090_);
lean_dec_ref(v_r2__3_1091_);
lean_dec_ref(v_r2__2p_1084_);
lean_dec_ref(v_r2__2_1085_);
lean_dec_ref(v_r2__1_1082_);
lean_dec_ref(v_D23_1079_);
lean_dec_ref(v_D13_1078_);
return v___x_1139_;
}
}
else
{
uint8_t v___x_1140_; 
v___x_1140_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode25(v_c_1052_, v_D13_1078_, v_D23_1079_, v_r2__1_1082_, v_r2__2_1085_, v_r2__2p_1084_, v_r2__3_1091_, v_r2__3p_1090_, v_r2__b_1095_, v_m23p_1107_, v_c13__d12_1102_, v_t33_1104_, v___x_1126_);
lean_dec_ref(v_t33_1104_);
lean_dec_ref(v_c13__d12_1102_);
lean_dec_ref(v_m23p_1107_);
lean_dec_ref(v_r2__b_1095_);
lean_dec_ref(v_r2__3p_1090_);
lean_dec_ref(v_r2__3_1091_);
lean_dec_ref(v_r2__2p_1084_);
lean_dec_ref(v_r2__2_1085_);
lean_dec_ref(v_r2__1_1082_);
lean_dec_ref(v_D23_1079_);
lean_dec_ref(v_D13_1078_);
return v___x_1140_;
}
}
else
{
uint8_t v___x_1141_; 
lean_dec_ref(v_t33_1104_);
lean_dec_ref(v_r2__3_1091_);
v___x_1141_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode14(v_c_1052_, v_D13_1078_, v_D23_1079_, v_r2__1_1082_, v_r2__2_1085_, v_r2__2p_1084_, v_r2__3p_1090_, v_r2__b_1095_, v_m23p_1107_, v_c13__d12_1102_, v_Q12__p_1123_, v___x_1132_);
lean_dec_ref(v_Q12__p_1123_);
lean_dec_ref(v_c13__d12_1102_);
lean_dec_ref(v_m23p_1107_);
lean_dec_ref(v_r2__b_1095_);
lean_dec_ref(v_r2__3p_1090_);
lean_dec_ref(v_r2__2p_1084_);
lean_dec_ref(v_r2__2_1085_);
lean_dec_ref(v_r2__1_1082_);
lean_dec_ref(v_D23_1079_);
lean_dec_ref(v_D13_1078_);
return v___x_1141_;
}
}
else
{
uint8_t v___x_1142_; 
lean_dec_ref(v_t33_1104_);
lean_dec_ref(v_r2__3_1091_);
v___x_1142_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode14(v_c_1052_, v_D13_1078_, v_D23_1079_, v_r2__1_1082_, v_r2__2_1085_, v_r2__2p_1084_, v_r2__3p_1090_, v_r2__b_1095_, v_m23p_1107_, v_c13__d12_1102_, v_Q12__p_1123_, v___x_1126_);
lean_dec_ref(v_Q12__p_1123_);
lean_dec_ref(v_c13__d12_1102_);
lean_dec_ref(v_m23p_1107_);
lean_dec_ref(v_r2__b_1095_);
lean_dec_ref(v_r2__3p_1090_);
lean_dec_ref(v_r2__2p_1084_);
lean_dec_ref(v_r2__2_1085_);
lean_dec_ref(v_r2__1_1082_);
lean_dec_ref(v_D23_1079_);
lean_dec_ref(v_D13_1078_);
return v___x_1142_;
}
}
else
{
uint8_t v___x_1143_; 
lean_dec_ref(v_m23p_1107_);
lean_dec_ref(v_c13__d12_1102_);
lean_dec_ref(v_r2__3p_1090_);
lean_dec_ref(v_r2__2_1085_);
lean_dec_ref(v_r2__2p_1084_);
v___x_1143_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode03(v_c_1052_, v_D13_1078_, v_D23_1079_, v_r2__1_1082_, v_r2__3_1091_, v_r2__b_1095_, v_t33_1104_, v_Q12__p_1123_, v___x_1128_);
lean_dec_ref(v_Q12__p_1123_);
lean_dec_ref(v_t33_1104_);
lean_dec_ref(v_r2__b_1095_);
lean_dec_ref(v_r2__3_1091_);
lean_dec_ref(v_r2__1_1082_);
lean_dec_ref(v_D23_1079_);
lean_dec_ref(v_D13_1078_);
return v___x_1143_;
}
}
else
{
uint8_t v___x_1144_; 
lean_dec_ref(v_m23p_1107_);
lean_dec_ref(v_c13__d12_1102_);
lean_dec_ref(v_r2__3p_1090_);
lean_dec_ref(v_r2__2_1085_);
lean_dec_ref(v_r2__2p_1084_);
v___x_1144_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode03(v_c_1052_, v_D13_1078_, v_D23_1079_, v_r2__1_1082_, v_r2__3_1091_, v_r2__b_1095_, v_t33_1104_, v_Q12__p_1123_, v___x_1126_);
lean_dec_ref(v_Q12__p_1123_);
lean_dec_ref(v_t33_1104_);
lean_dec_ref(v_r2__b_1095_);
lean_dec_ref(v_r2__3_1091_);
lean_dec_ref(v_r2__1_1082_);
lean_dec_ref(v_D23_1079_);
lean_dec_ref(v_D13_1078_);
return v___x_1144_;
}
}
else
{
uint8_t v___x_1145_; 
lean_dec_ref(v_m23p_1107_);
lean_dec_ref(v_t33_1104_);
lean_dec_ref(v_r2__3_1091_);
lean_dec_ref(v_r2__3p_1090_);
lean_dec_ref(v_r2__2p_1084_);
v___x_1145_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode6(v_c_1052_, v_D13_1078_, v_D23_1079_, v_r2__1_1082_, v_r2__2_1085_, v_r2__b_1095_, v_c13__d12_1102_, v_Q12__p_1123_);
lean_dec_ref(v_Q12__p_1123_);
lean_dec_ref(v_c13__d12_1102_);
lean_dec_ref(v_r2__b_1095_);
lean_dec_ref(v_r2__2_1085_);
lean_dec_ref(v_r2__1_1082_);
lean_dec_ref(v_D23_1079_);
lean_dec_ref(v_D13_1078_);
return v___x_1145_;
}
}
else
{
uint8_t v___x_1146_; 
lean_dec_ref(v_r2__3p_1090_);
lean_dec_ref(v_r2__2p_1084_);
v___x_1146_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode8(v_c_1052_, v_Q2_1076_, v_D13_1078_, v_D23_1079_, v_r2__1_1082_, v_r2__2_1085_, v_r2__3_1091_, v_r2__b_1095_, v_trad_1055_);
lean_dec_ref(v_r2__b_1095_);
lean_dec_ref(v_r2__3_1091_);
lean_dec_ref(v_r2__2_1085_);
lean_dec_ref(v_r2__1_1082_);
lean_dec_ref(v_D23_1079_);
lean_dec_ref(v_D13_1078_);
lean_dec_ref(v_Q2_1076_);
return v___x_1146_;
}
}
else
{
uint8_t v___x_1147_; 
lean_dec_ref(v_r2__3p_1090_);
lean_dec_ref(v_r2__2p_1084_);
lean_dec(v_trad_1055_);
v___x_1147_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainMode7(v_c_1052_, v_Q2_1076_, v_D13_1078_, v_D23_1079_, v_r2__1_1082_, v_r2__2_1085_, v_r2__3_1091_, v_r2__b_1095_);
lean_dec_ref(v_r2__b_1095_);
lean_dec_ref(v_r2__3_1091_);
lean_dec_ref(v_r2__2_1085_);
lean_dec_ref(v_r2__1_1082_);
lean_dec_ref(v_D23_1079_);
lean_dec_ref(v_D13_1078_);
lean_dec_ref(v_Q2_1076_);
return v___x_1147_;
}
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBranch___boxed(lean_object* v_c_1148_, lean_object* v_Q_1149_, lean_object* v_mode_1150_, lean_object* v_trad_1151_){
_start:
{
uint8_t v_res_1152_; lean_object* v_r_1153_; 
v_res_1152_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBranch(v_c_1148_, v_Q_1149_, v_mode_1150_, v_trad_1151_);
lean_dec(v_mode_1150_);
lean_dec_ref(v_Q_1149_);
lean_dec_ref(v_c_1148_);
v_r_1153_ = lean_box(v_res_1152_);
return v_r_1153_;
}
}
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBranches3(lean_object* v_ctx_1154_, lean_object* v_Q0_1155_, lean_object* v_m0_1156_, lean_object* v_m1_1157_, lean_object* v_m2_1158_, lean_object* v_trad_1159_){
_start:
{
lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v_Q1_1162_; uint8_t v_ok_1163_; 
v___x_1160_ = lean_obj_once(&l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__RE___closed__0, &l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__RE___closed__0_once, _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__RE___closed__0);
v___x_1161_ = lean_obj_once(&l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__IM___closed__0, &l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__IM___closed__0_once, _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__IM___closed__0);
v_Q1_1162_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMulUnit(v___x_1160_, v___x_1161_, v_Q0_1155_);
v_ok_1163_ = lean_ctor_get_uint8(v_Q1_1162_, sizeof(void*)*6);
if (v_ok_1163_ == 0)
{
lean_dec_ref(v_Q1_1162_);
lean_dec(v_trad_1159_);
return v_ok_1163_;
}
else
{
lean_object* v___x_1164_; lean_object* v_Q2_1165_; uint8_t v_ok_1166_; 
v___x_1164_ = lean_obj_once(&l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM2__IM___closed__0, &l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM2__IM___closed__0_once, _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM2__IM___closed__0);
v_Q2_1165_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kMulUnit(v___x_1160_, v___x_1164_, v_Q0_1155_);
v_ok_1166_ = lean_ctor_get_uint8(v_Q2_1165_, sizeof(void*)*6);
if (v_ok_1166_ == 0)
{
lean_dec_ref(v_Q2_1165_);
lean_dec_ref(v_Q1_1162_);
lean_dec(v_trad_1159_);
return v_ok_1166_;
}
else
{
uint8_t v___x_1167_; 
lean_inc(v_trad_1159_);
v___x_1167_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBranch(v_ctx_1154_, v_Q0_1155_, v_m0_1156_, v_trad_1159_);
if (v___x_1167_ == 0)
{
lean_dec_ref(v_Q2_1165_);
lean_dec_ref(v_Q1_1162_);
lean_dec(v_trad_1159_);
return v___x_1167_;
}
else
{
uint8_t v___x_1168_; 
lean_inc(v_trad_1159_);
v___x_1168_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBranch(v_ctx_1154_, v_Q1_1162_, v_m1_1157_, v_trad_1159_);
lean_dec_ref(v_Q1_1162_);
if (v___x_1168_ == 0)
{
lean_dec_ref(v_Q2_1165_);
lean_dec(v_trad_1159_);
return v___x_1168_;
}
else
{
uint8_t v___x_1169_; 
v___x_1169_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBranch(v_ctx_1154_, v_Q2_1165_, v_m2_1158_, v_trad_1159_);
lean_dec_ref(v_Q2_1165_);
return v___x_1169_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBranches3___boxed(lean_object* v_ctx_1170_, lean_object* v_Q0_1171_, lean_object* v_m0_1172_, lean_object* v_m1_1173_, lean_object* v_m2_1174_, lean_object* v_trad_1175_){
_start:
{
uint8_t v_res_1176_; lean_object* v_r_1177_; 
v_res_1176_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBranches3(v_ctx_1170_, v_Q0_1171_, v_m0_1172_, v_m1_1173_, v_m2_1174_, v_trad_1175_);
lean_dec(v_m2_1174_);
lean_dec(v_m1_1173_);
lean_dec(v_m0_1172_);
lean_dec_ref(v_Q0_1171_);
lean_dec_ref(v_ctx_1170_);
v_r_1177_ = lean_box(v_res_1176_);
return v_r_1177_;
}
}
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBoxCtx(lean_object* v_ctx_1178_, lean_object* v_cert_1179_){
_start:
{
lean_object* v_qmode_1180_; lean_object* v_qre_1181_; lean_object* v_qim_1182_; lean_object* v_yqr_1183_; lean_object* v_yqi_1184_; lean_object* v_qrad_1185_; lean_object* v_m0_1186_; lean_object* v_m1_1187_; lean_object* v_m2_1188_; lean_object* v___x_1189_; uint8_t v___x_1190_; 
v_qmode_1180_ = lean_ctor_get(v_cert_1179_, 11);
lean_inc(v_qmode_1180_);
v_qre_1181_ = lean_ctor_get(v_cert_1179_, 12);
lean_inc(v_qre_1181_);
v_qim_1182_ = lean_ctor_get(v_cert_1179_, 13);
lean_inc(v_qim_1182_);
v_yqr_1183_ = lean_ctor_get(v_cert_1179_, 14);
lean_inc(v_yqr_1183_);
v_yqi_1184_ = lean_ctor_get(v_cert_1179_, 15);
lean_inc(v_yqi_1184_);
v_qrad_1185_ = lean_ctor_get(v_cert_1179_, 16);
lean_inc(v_qrad_1185_);
v_m0_1186_ = lean_ctor_get(v_cert_1179_, 17);
lean_inc(v_m0_1186_);
v_m1_1187_ = lean_ctor_get(v_cert_1179_, 18);
lean_inc(v_m1_1187_);
v_m2_1188_ = lean_ctor_get(v_cert_1179_, 19);
lean_inc(v_m2_1188_);
lean_dec_ref(v_cert_1179_);
v___x_1189_ = lean_unsigned_to_nat(1u);
v___x_1190_ = lean_nat_dec_eq(v_qmode_1180_, v___x_1189_);
if (v___x_1190_ == 0)
{
lean_object* v___x_1191_; uint8_t v___x_1192_; 
v___x_1191_ = lean_unsigned_to_nat(0u);
v___x_1192_ = lean_nat_dec_eq(v_qmode_1180_, v___x_1191_);
lean_dec(v_qmode_1180_);
if (v___x_1192_ == 0)
{
lean_dec(v_m2_1188_);
lean_dec(v_m1_1187_);
lean_dec(v_m0_1186_);
lean_dec(v_qrad_1185_);
lean_dec(v_yqi_1184_);
lean_dec(v_yqr_1183_);
lean_dec(v_qim_1182_);
lean_dec(v_qre_1181_);
lean_dec_ref(v_ctx_1178_);
return v___x_1192_;
}
else
{
lean_object* v_M_1193_; lean_object* v_rq_1194_; lean_object* v___x_1195_; 
v_M_1193_ = lean_ctor_get(v_ctx_1178_, 7);
v_rq_1194_ = lean_ctor_get(v_ctx_1178_, 24);
lean_inc_ref(v_rq_1194_);
lean_inc_ref(v_M_1193_);
v___x_1195_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_kSolveQ0(v_M_1193_, v_rq_1194_, v_qre_1181_, v_qim_1182_, v_yqr_1183_, v_yqi_1184_);
lean_dec(v_yqi_1184_);
lean_dec(v_yqr_1183_);
lean_dec(v_qim_1182_);
lean_dec(v_qre_1181_);
if (lean_obj_tag(v___x_1195_) == 0)
{
lean_dec(v_m2_1188_);
lean_dec(v_m1_1187_);
lean_dec(v_m0_1186_);
lean_dec(v_qrad_1185_);
lean_dec_ref(v_ctx_1178_);
return v___x_1190_;
}
else
{
lean_object* v_val_1196_; uint8_t v___x_1197_; 
v_val_1196_ = lean_ctor_get(v___x_1195_, 0);
lean_inc(v_val_1196_);
lean_dec_ref_known(v___x_1195_, 1);
v___x_1197_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBranches3(v_ctx_1178_, v_val_1196_, v_m0_1186_, v_m1_1187_, v_m2_1188_, v_qrad_1185_);
lean_dec(v_m2_1188_);
lean_dec(v_m1_1187_);
lean_dec(v_m0_1186_);
lean_dec(v_val_1196_);
lean_dec_ref(v_ctx_1178_);
return v___x_1197_;
}
}
}
else
{
lean_object* v_M_1198_; lean_object* v_rq_1199_; uint8_t v___x_1200_; 
lean_dec(v_m2_1188_);
lean_dec(v_m1_1187_);
lean_dec(v_yqi_1184_);
lean_dec(v_yqr_1183_);
lean_dec(v_qim_1182_);
lean_dec(v_qre_1181_);
lean_dec(v_qmode_1180_);
v_M_1198_ = lean_ctor_get(v_ctx_1178_, 7);
v_rq_1199_ = lean_ctor_get(v_ctx_1178_, 24);
v___x_1200_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_kQ0DiskCheck(v_M_1198_, v_rq_1199_, v_qrad_1185_);
if (v___x_1200_ == 0)
{
lean_dec(v_m0_1186_);
lean_dec(v_qrad_1185_);
lean_dec_ref(v_ctx_1178_);
return v___x_1200_;
}
else
{
lean_object* v___x_1201_; uint8_t v___x_1202_; 
lean_inc(v_qrad_1185_);
v___x_1201_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_kDisk(v_qrad_1185_);
v___x_1202_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBranch(v_ctx_1178_, v___x_1201_, v_m0_1186_, v_qrad_1185_);
lean_dec(v_m0_1186_);
lean_dec_ref(v___x_1201_);
lean_dec_ref(v_ctx_1178_);
return v___x_1202_;
}
}
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBoxCtx___boxed(lean_object* v_ctx_1203_, lean_object* v_cert_1204_){
_start:
{
uint8_t v_res_1205_; lean_object* v_r_1206_; 
v_res_1205_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBoxCtx(v_ctx_1203_, v_cert_1204_);
v_r_1206_ = lean_box(v_res_1205_);
return v_r_1206_;
}
}
static lean_object* _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBox___closed__0(void){
_start:
{
lean_object* v___x_1207_; 
v___x_1207_ = lean_cstr_to_nat("100433627766186892221372630771322662657637687111424552206336");
return v___x_1207_;
}
}
static lean_object* _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBox___closed__1(void){
_start:
{
lean_object* v___x_1208_; 
v___x_1208_ = lean_cstr_to_nat("10218702384817765435680628290748613458265350453429542612493041881278524886369096016818984783322294789577433327842265575649138882500575199542984559607218336872038429045509558663769793133795138494375185186532064890845853749530218856391110938974453986086436459043203870933208875495579361330830770176");
return v___x_1208_;
}
}
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBox(lean_object* v_cert_1209_){
_start:
{
lean_object* v_x2m_1210_; lean_object* v_x2r_1211_; lean_object* v_s3m_1212_; lean_object* v_s3r_1213_; lean_object* v_prm_1214_; lean_object* v_pim_1215_; lean_object* v_prad_1216_; lean_object* v_wre_1217_; lean_object* v_wim_1218_; lean_object* v_ywr_1219_; lean_object* v_ywi_1220_; lean_object* v___x_1221_; lean_object* v_x2_1222_; uint8_t v_ok_1223_; 
v_x2m_1210_ = lean_ctor_get(v_cert_1209_, 0);
v_x2r_1211_ = lean_ctor_get(v_cert_1209_, 1);
v_s3m_1212_ = lean_ctor_get(v_cert_1209_, 2);
v_s3r_1213_ = lean_ctor_get(v_cert_1209_, 3);
v_prm_1214_ = lean_ctor_get(v_cert_1209_, 4);
v_pim_1215_ = lean_ctor_get(v_cert_1209_, 5);
v_prad_1216_ = lean_ctor_get(v_cert_1209_, 6);
v_wre_1217_ = lean_ctor_get(v_cert_1209_, 7);
v_wim_1218_ = lean_ctor_get(v_cert_1209_, 8);
v_ywr_1219_ = lean_ctor_get(v_cert_1209_, 9);
v_ywi_1220_ = lean_ctor_get(v_cert_1209_, 10);
v___x_1221_ = lean_obj_once(&l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBox___closed__0, &l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBox___closed__0_once, _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBox___closed__0);
v_x2_1222_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kVar(v___x_1221_, v_x2m_1210_, v_x2r_1211_);
v_ok_1223_ = lean_ctor_get_uint8(v_x2_1222_, sizeof(void*)*6);
if (v_ok_1223_ == 0)
{
lean_dec_ref(v_x2_1222_);
lean_dec_ref(v_cert_1209_);
return v_ok_1223_;
}
else
{
lean_object* v___x_1224_; lean_object* v_s3_1225_; uint8_t v_ok_1226_; 
v___x_1224_ = lean_obj_once(&l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBox___closed__1, &l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBox___closed__1_once, _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBox___closed__1);
v_s3_1225_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kVar(v___x_1224_, v_s3m_1212_, v_s3r_1213_);
v_ok_1226_ = lean_ctor_get_uint8(v_s3_1225_, sizeof(void*)*6);
if (v_ok_1226_ == 0)
{
lean_dec_ref(v_s3_1225_);
lean_dec_ref(v_x2_1222_);
lean_dec_ref(v_cert_1209_);
return v_ok_1226_;
}
else
{
lean_object* v_P_1227_; uint8_t v_ok_1228_; 
lean_inc(v_prad_1216_);
v_P_1227_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kVarC(v_prm_1214_, v_pim_1215_, v_prad_1216_);
v_ok_1228_ = lean_ctor_get_uint8(v_P_1227_, sizeof(void*)*6);
if (v_ok_1228_ == 0)
{
lean_dec_ref(v_P_1227_);
lean_dec_ref(v_s3_1225_);
lean_dec_ref(v_x2_1222_);
lean_dec_ref(v_cert_1209_);
return v_ok_1228_;
}
else
{
lean_object* v___x_1229_; 
v___x_1229_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_kSolveW(v_x2_1222_, v_s3_1225_, v_wre_1217_, v_wim_1218_, v_ywr_1219_, v_ywi_1220_);
if (lean_obj_tag(v___x_1229_) == 0)
{
uint8_t v___x_1230_; 
lean_dec_ref(v_P_1227_);
lean_dec_ref(v_s3_1225_);
lean_dec_ref(v_x2_1222_);
lean_dec_ref(v_cert_1209_);
v___x_1230_ = 0;
return v___x_1230_;
}
else
{
lean_object* v_val_1231_; lean_object* v___x_1232_; uint8_t v___x_1233_; 
v_val_1231_ = lean_ctor_get(v___x_1229_, 0);
lean_inc(v_val_1231_);
lean_dec_ref_known(v___x_1229_, 1);
v___x_1232_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_mkMainCtx(v_x2_1222_, v_s3_1225_, v_val_1231_, v_P_1227_);
lean_dec_ref(v_s3_1225_);
lean_dec_ref(v_x2_1222_);
v___x_1233_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBoxCtx(v___x_1232_, v_cert_1209_);
return v___x_1233_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBox___boxed(lean_object* v_cert_1234_){
_start:
{
uint8_t v_res_1235_; lean_object* v_r_1236_; 
v_res_1235_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBox(v_cert_1234_);
v_r_1236_ = lean_box(v_res_1235_);
return v_r_1236_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBoxList_spec__0(lean_object* v_x_1237_){
_start:
{
if (lean_obj_tag(v_x_1237_) == 0)
{
uint8_t v___x_1238_; 
v___x_1238_ = 1;
return v___x_1238_;
}
else
{
lean_object* v_head_1239_; lean_object* v_tail_1240_; uint8_t v___x_1241_; 
v_head_1239_ = lean_ctor_get(v_x_1237_, 0);
lean_inc(v_head_1239_);
v_tail_1240_ = lean_ctor_get(v_x_1237_, 1);
lean_inc(v_tail_1240_);
lean_dec_ref_known(v_x_1237_, 2);
v___x_1241_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBox(v_head_1239_);
if (v___x_1241_ == 0)
{
lean_dec(v_tail_1240_);
return v___x_1241_;
}
else
{
v_x_1237_ = v_tail_1240_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBoxList_spec__0___boxed(lean_object* v_x_1243_){
_start:
{
uint8_t v_res_1244_; lean_object* v_r_1245_; 
v_res_1244_ = l_List_all___at___00Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBoxList_spec__0(v_x_1243_);
v_r_1245_ = lean_box(v_res_1244_);
return v_r_1245_;
}
}
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBoxList(lean_object* v_certs_1246_){
_start:
{
uint8_t v___x_1247_; 
v___x_1247_ = l_List_all___at___00Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBoxList_spec__0(v_certs_1246_);
return v___x_1247_;
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBoxList___boxed(lean_object* v_certs_1248_){
_start:
{
uint8_t v_res_1249_; lean_object* v_r_1250_; 
v_res_1249_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBoxList(v_certs_1248_);
v_r_1250_ = lean_box(v_res_1249_);
return v_r_1250_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_CaseIpB2KronTM2Defs__v1(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_CaseIpB2SheetWKernel__v1(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
lean_initialize_runtime_module();
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_CaseIpB2KronTM2Defs__v1(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__RE = _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__RE();
lean_mark_persistent(l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__RE);
l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__IM = _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__IM();
lean_mark_persistent(l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM1__IM);
l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM2__RE = _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM2__RE();
lean_mark_persistent(l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM2__RE);
l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM2__IM = _init_l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM2__IM();
lean_mark_persistent(l_Smale6AllMasses_CaseIpB2_SheetWKernel_K__OM2__IM);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
