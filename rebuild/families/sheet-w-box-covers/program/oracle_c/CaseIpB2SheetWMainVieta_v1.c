// Lean compiler output
// Module: CaseIpB2SheetWMainVieta_v1
// Imports: public import Init public meta import Init public import CaseIpB2SheetWPi_v1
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
lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPi_kSolveWVieta(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Smale6AllMasses_CaseIpB2_SheetWKernel_mkMainCtx(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBoxCtx(lean_object*, lean_object*);
static lean_once_cell_t l_Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVieta___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVieta___closed__0;
static lean_once_cell_t l_Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVieta___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVieta___closed__1;
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVieta(lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVieta___boxed(lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVietaList_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVietaList_spec__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVietaList(lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVietaList___boxed(lean_object*);
static lean_object* _init_l_Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVieta___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = lean_cstr_to_nat("100433627766186892221372630771322662657637687111424552206336");
return v___x_1_;
}
}
static lean_object* _init_l_Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVieta___closed__1(void){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_cstr_to_nat("10218702384817765435680628290748613458265350453429542612493041881278524886369096016818984783322294789577433327842265575649138882500575199542984559607218336872038429045509558663769793133795138494375185186532064890845853749530218856391110938974453986086436459043203870933208875495579361330830770176");
return v___x_2_;
}
}
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVieta(lean_object* v_cert_3_){
_start:
{
lean_object* v_x2m_4_; lean_object* v_x2r_5_; lean_object* v_s3m_6_; lean_object* v_s3r_7_; lean_object* v_prm_8_; lean_object* v_pim_9_; lean_object* v_prad_10_; lean_object* v_wre_11_; lean_object* v_wim_12_; lean_object* v_ywr_13_; lean_object* v_ywi_14_; lean_object* v___x_15_; lean_object* v_x2_16_; uint8_t v_ok_17_; 
v_x2m_4_ = lean_ctor_get(v_cert_3_, 0);
v_x2r_5_ = lean_ctor_get(v_cert_3_, 1);
v_s3m_6_ = lean_ctor_get(v_cert_3_, 2);
v_s3r_7_ = lean_ctor_get(v_cert_3_, 3);
v_prm_8_ = lean_ctor_get(v_cert_3_, 4);
v_pim_9_ = lean_ctor_get(v_cert_3_, 5);
v_prad_10_ = lean_ctor_get(v_cert_3_, 6);
v_wre_11_ = lean_ctor_get(v_cert_3_, 7);
v_wim_12_ = lean_ctor_get(v_cert_3_, 8);
v_ywr_13_ = lean_ctor_get(v_cert_3_, 9);
v_ywi_14_ = lean_ctor_get(v_cert_3_, 10);
v___x_15_ = lean_obj_once(&l_Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVieta___closed__0, &l_Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVieta___closed__0_once, _init_l_Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVieta___closed__0);
v_x2_16_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kVar(v___x_15_, v_x2m_4_, v_x2r_5_);
v_ok_17_ = lean_ctor_get_uint8(v_x2_16_, sizeof(void*)*6);
if (v_ok_17_ == 0)
{
lean_dec_ref(v_x2_16_);
lean_dec_ref(v_cert_3_);
return v_ok_17_;
}
else
{
lean_object* v___x_18_; lean_object* v_s3_19_; uint8_t v_ok_20_; 
v___x_18_ = lean_obj_once(&l_Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVieta___closed__1, &l_Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVieta___closed__1_once, _init_l_Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVieta___closed__1);
v_s3_19_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kVar(v___x_18_, v_s3m_6_, v_s3r_7_);
v_ok_20_ = lean_ctor_get_uint8(v_s3_19_, sizeof(void*)*6);
if (v_ok_20_ == 0)
{
lean_dec_ref(v_s3_19_);
lean_dec_ref(v_x2_16_);
lean_dec_ref(v_cert_3_);
return v_ok_20_;
}
else
{
lean_object* v_P_21_; uint8_t v_ok_22_; 
lean_inc(v_prad_10_);
v_P_21_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kVarC(v_prm_8_, v_pim_9_, v_prad_10_);
v_ok_22_ = lean_ctor_get_uint8(v_P_21_, sizeof(void*)*6);
if (v_ok_22_ == 0)
{
lean_dec_ref(v_P_21_);
lean_dec_ref(v_s3_19_);
lean_dec_ref(v_x2_16_);
lean_dec_ref(v_cert_3_);
return v_ok_22_;
}
else
{
lean_object* v___x_23_; 
v___x_23_ = l_Smale6AllMasses_CaseIpB2_SheetWPi_kSolveWVieta(v_x2_16_, v_s3_19_, v_wre_11_, v_wim_12_, v_ywr_13_, v_ywi_14_);
if (lean_obj_tag(v___x_23_) == 0)
{
uint8_t v___x_24_; 
lean_dec_ref(v_P_21_);
lean_dec_ref(v_s3_19_);
lean_dec_ref(v_x2_16_);
lean_dec_ref(v_cert_3_);
v___x_24_ = 0;
return v___x_24_;
}
else
{
lean_object* v_val_25_; lean_object* v___x_26_; uint8_t v___x_27_; 
v_val_25_ = lean_ctor_get(v___x_23_, 0);
lean_inc(v_val_25_);
lean_dec_ref_known(v___x_23_, 1);
v___x_26_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_mkMainCtx(v_x2_16_, v_s3_19_, v_val_25_, v_P_21_);
lean_dec_ref(v_s3_19_);
lean_dec_ref(v_x2_16_);
v___x_27_ = l_Smale6AllMasses_CaseIpB2_SheetWKernel_checkMainBoxCtx(v___x_26_, v_cert_3_);
return v___x_27_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVieta___boxed(lean_object* v_cert_28_){
_start:
{
uint8_t v_res_29_; lean_object* v_r_30_; 
v_res_29_ = l_Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVieta(v_cert_28_);
v_r_30_ = lean_box(v_res_29_);
return v_r_30_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVietaList_spec__0(lean_object* v_x_31_){
_start:
{
if (lean_obj_tag(v_x_31_) == 0)
{
uint8_t v___x_32_; 
v___x_32_ = 1;
return v___x_32_;
}
else
{
lean_object* v_head_33_; lean_object* v_tail_34_; uint8_t v___x_35_; 
v_head_33_ = lean_ctor_get(v_x_31_, 0);
lean_inc(v_head_33_);
v_tail_34_ = lean_ctor_get(v_x_31_, 1);
lean_inc(v_tail_34_);
lean_dec_ref_known(v_x_31_, 2);
v___x_35_ = l_Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVieta(v_head_33_);
if (v___x_35_ == 0)
{
lean_dec(v_tail_34_);
return v___x_35_;
}
else
{
v_x_31_ = v_tail_34_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVietaList_spec__0___boxed(lean_object* v_x_37_){
_start:
{
uint8_t v_res_38_; lean_object* v_r_39_; 
v_res_38_ = l_List_all___at___00Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVietaList_spec__0(v_x_37_);
v_r_39_ = lean_box(v_res_38_);
return v_r_39_;
}
}
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVietaList(lean_object* v_certs_40_){
_start:
{
uint8_t v___x_41_; 
v___x_41_ = l_List_all___at___00Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVietaList_spec__0(v_certs_40_);
return v___x_41_;
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVietaList___boxed(lean_object* v_certs_42_){
_start:
{
uint8_t v_res_43_; lean_object* v_r_44_; 
v_res_43_ = l_Smale6AllMasses_CaseIpB2_SheetWMainVieta_checkMainBoxVietaList(v_certs_42_);
v_r_44_ = lean_box(v_res_43_);
return v_r_44_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_CaseIpB2SheetWPi__v1(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_CaseIpB2SheetWMainVieta__v1(uint8_t builtin) {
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
res = initialize_CaseIpB2SheetWPi__v1(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
