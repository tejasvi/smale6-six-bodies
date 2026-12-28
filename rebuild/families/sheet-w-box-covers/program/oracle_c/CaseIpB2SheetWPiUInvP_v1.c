// Lean compiler output
// Module: CaseIpB2SheetWPiUInvP_v1
// Imports: public import Init public meta import Init public import CaseIpB2SheetWGlobalTree_v1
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
lean_object* l_Smale6AllMasses_CaseIpB2_KronTM2_kVarC(lean_object*, lean_object*, lean_object*);
lean_object* l_Smale6AllMasses_CaseIpB2_SheetWUCorner_buildUCornerStage(lean_object*);
lean_object* l_Smale6AllMasses_CaseIpB2_SheetWUCorner_kInv(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Smale6AllMasses_CaseIpB2_SheetWUCorner_mkUCornerMainCtx(lean_object*, lean_object*);
uint8_t l_Smale6AllMasses_CaseIpB2_SheetWUCorner_checkUCornerQStage(lean_object*, lean_object*);
uint8_t l_Smale6AllMasses_CaseIpB2_SheetWPi_checkPiUBox(lean_object*);
uint8_t l_Smale6AllMasses_CaseIpB2_SheetWGlobalTree_inDiskBiased(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Smale6AllMasses_CaseIpB2_SheetWGlobalTree_inRealBiased(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Smale6AllMasses_CaseIpB2_SheetWGlobalTree_okB7cLeaf(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_checkPiUInvPBox(lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_checkPiUInvPBox___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_PiUAnyBoxCert_ctorIdx(lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_PiUAnyBoxCert_ctorIdx___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_PiUAnyBoxCert_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_PiUAnyBoxCert_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_PiUAnyBoxCert_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_PiUAnyBoxCert_pi_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_PiUAnyBoxCert_pi_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_PiUAnyBoxCert_invp_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_PiUAnyBoxCert_invp_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_checkPiUAnyBox(lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_checkPiUAnyBox___boxed(lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00Smale6AllMasses_CaseIpB2_SheetWPiUInvP_checkPiUAnyBoxList_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00Smale6AllMasses_CaseIpB2_SheetWPiUInvP_checkPiUAnyBoxList_spec__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_checkPiUAnyBoxList(lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_checkPiUAnyBoxList___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_okB7cInvPLeaf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_okB7cInvPLeaf___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_okB7cAnyLeaf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_okB7cAnyLeaf___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_checkPiUInvPBox(lean_object* v_cert_1_){
_start:
{
lean_object* v_base_2_; lean_object* v_pirm_3_; lean_object* v_piim_4_; lean_object* v_pirad_5_; lean_object* v_pre_6_; lean_object* v_pim_7_; lean_object* v_ypr_8_; lean_object* v_ypi_9_; lean_object* v_qmode_10_; lean_object* v_qre_11_; lean_object* v_qim_12_; lean_object* v_yqr_13_; lean_object* v_yqi_14_; lean_object* v_qrad_15_; lean_object* v_m0_16_; lean_object* v_m1_17_; lean_object* v_m2_18_; lean_object* v_Pi_19_; uint8_t v_ok_20_; 
v_base_2_ = lean_ctor_get(v_cert_1_, 0);
lean_inc_ref(v_base_2_);
v_pirm_3_ = lean_ctor_get(v_cert_1_, 1);
lean_inc(v_pirm_3_);
v_piim_4_ = lean_ctor_get(v_cert_1_, 2);
lean_inc(v_piim_4_);
v_pirad_5_ = lean_ctor_get(v_cert_1_, 3);
lean_inc_n(v_pirad_5_, 2);
v_pre_6_ = lean_ctor_get(v_cert_1_, 4);
lean_inc(v_pre_6_);
v_pim_7_ = lean_ctor_get(v_cert_1_, 5);
lean_inc(v_pim_7_);
v_ypr_8_ = lean_ctor_get(v_cert_1_, 6);
lean_inc(v_ypr_8_);
v_ypi_9_ = lean_ctor_get(v_cert_1_, 7);
lean_inc(v_ypi_9_);
v_qmode_10_ = lean_ctor_get(v_cert_1_, 8);
lean_inc(v_qmode_10_);
v_qre_11_ = lean_ctor_get(v_cert_1_, 9);
lean_inc(v_qre_11_);
v_qim_12_ = lean_ctor_get(v_cert_1_, 10);
lean_inc(v_qim_12_);
v_yqr_13_ = lean_ctor_get(v_cert_1_, 11);
lean_inc(v_yqr_13_);
v_yqi_14_ = lean_ctor_get(v_cert_1_, 12);
lean_inc(v_yqi_14_);
v_qrad_15_ = lean_ctor_get(v_cert_1_, 13);
lean_inc(v_qrad_15_);
v_m0_16_ = lean_ctor_get(v_cert_1_, 14);
lean_inc(v_m0_16_);
v_m1_17_ = lean_ctor_get(v_cert_1_, 15);
lean_inc(v_m1_17_);
v_m2_18_ = lean_ctor_get(v_cert_1_, 16);
lean_inc(v_m2_18_);
lean_dec_ref(v_cert_1_);
v_Pi_19_ = l_Smale6AllMasses_CaseIpB2_KronTM2_kVarC(v_pirm_3_, v_piim_4_, v_pirad_5_);
v_ok_20_ = lean_ctor_get_uint8(v_Pi_19_, sizeof(void*)*6);
if (v_ok_20_ == 0)
{
lean_dec_ref(v_Pi_19_);
lean_dec(v_m2_18_);
lean_dec(v_m1_17_);
lean_dec(v_m0_16_);
lean_dec(v_qrad_15_);
lean_dec(v_yqi_14_);
lean_dec(v_yqr_13_);
lean_dec(v_qim_12_);
lean_dec(v_qre_11_);
lean_dec(v_qmode_10_);
lean_dec(v_ypi_9_);
lean_dec(v_ypr_8_);
lean_dec(v_pim_7_);
lean_dec(v_pre_6_);
lean_dec(v_pirad_5_);
lean_dec(v_piim_4_);
lean_dec(v_pirm_3_);
lean_dec_ref(v_base_2_);
return v_ok_20_;
}
else
{
uint8_t v___x_21_; lean_object* v___x_22_; 
v___x_21_ = 0;
v___x_22_ = l_Smale6AllMasses_CaseIpB2_SheetWUCorner_buildUCornerStage(v_base_2_);
switch(lean_obj_tag(v___x_22_))
{
case 0:
{
lean_dec_ref(v_Pi_19_);
lean_dec(v_m2_18_);
lean_dec(v_m1_17_);
lean_dec(v_m0_16_);
lean_dec(v_qrad_15_);
lean_dec(v_yqi_14_);
lean_dec(v_yqr_13_);
lean_dec(v_qim_12_);
lean_dec(v_qre_11_);
lean_dec(v_qmode_10_);
lean_dec(v_ypi_9_);
lean_dec(v_ypr_8_);
lean_dec(v_pim_7_);
lean_dec(v_pre_6_);
lean_dec(v_pirad_5_);
lean_dec(v_piim_4_);
lean_dec(v_pirm_3_);
lean_dec_ref(v_base_2_);
return v_ok_20_;
}
case 1:
{
lean_object* v_a_23_; lean_object* v___x_24_; 
v_a_23_ = lean_ctor_get(v___x_22_, 0);
lean_inc_ref(v_a_23_);
lean_dec_ref_known(v___x_22_, 1);
v___x_24_ = l_Smale6AllMasses_CaseIpB2_SheetWUCorner_kInv(v_Pi_19_, v_pre_6_, v_pim_7_, v_ypr_8_, v_ypi_9_);
lean_dec(v_ypi_9_);
lean_dec(v_ypr_8_);
lean_dec(v_pim_7_);
lean_dec(v_pre_6_);
if (lean_obj_tag(v___x_24_) == 0)
{
lean_dec_ref(v_a_23_);
lean_dec(v_m2_18_);
lean_dec(v_m1_17_);
lean_dec(v_m0_16_);
lean_dec(v_qrad_15_);
lean_dec(v_yqi_14_);
lean_dec(v_yqr_13_);
lean_dec(v_qim_12_);
lean_dec(v_qre_11_);
lean_dec(v_qmode_10_);
lean_dec(v_pirad_5_);
lean_dec(v_piim_4_);
lean_dec(v_pirm_3_);
lean_dec_ref(v_base_2_);
return v___x_21_;
}
else
{
lean_object* v_val_25_; lean_object* v_uc_26_; lean_object* v___x_27_; uint8_t v___x_28_; 
v_val_25_ = lean_ctor_get(v___x_24_, 0);
lean_inc(v_val_25_);
lean_dec_ref_known(v___x_24_, 1);
v_uc_26_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_uc_26_, 0, v_base_2_);
lean_ctor_set(v_uc_26_, 1, v_pirm_3_);
lean_ctor_set(v_uc_26_, 2, v_piim_4_);
lean_ctor_set(v_uc_26_, 3, v_pirad_5_);
lean_ctor_set(v_uc_26_, 4, v_qmode_10_);
lean_ctor_set(v_uc_26_, 5, v_qre_11_);
lean_ctor_set(v_uc_26_, 6, v_qim_12_);
lean_ctor_set(v_uc_26_, 7, v_yqr_13_);
lean_ctor_set(v_uc_26_, 8, v_yqi_14_);
lean_ctor_set(v_uc_26_, 9, v_qrad_15_);
lean_ctor_set(v_uc_26_, 10, v_m0_16_);
lean_ctor_set(v_uc_26_, 11, v_m1_17_);
lean_ctor_set(v_uc_26_, 12, v_m2_18_);
v___x_27_ = l_Smale6AllMasses_CaseIpB2_SheetWUCorner_mkUCornerMainCtx(v_a_23_, v_val_25_);
v___x_28_ = l_Smale6AllMasses_CaseIpB2_SheetWUCorner_checkUCornerQStage(v___x_27_, v_uc_26_);
return v___x_28_;
}
}
default: 
{
lean_dec_ref(v_Pi_19_);
lean_dec(v_m2_18_);
lean_dec(v_m1_17_);
lean_dec(v_m0_16_);
lean_dec(v_qrad_15_);
lean_dec(v_yqi_14_);
lean_dec(v_yqr_13_);
lean_dec(v_qim_12_);
lean_dec(v_qre_11_);
lean_dec(v_qmode_10_);
lean_dec(v_ypi_9_);
lean_dec(v_ypr_8_);
lean_dec(v_pim_7_);
lean_dec(v_pre_6_);
lean_dec(v_pirad_5_);
lean_dec(v_piim_4_);
lean_dec(v_pirm_3_);
lean_dec_ref(v_base_2_);
return v___x_21_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_checkPiUInvPBox___boxed(lean_object* v_cert_29_){
_start:
{
uint8_t v_res_30_; lean_object* v_r_31_; 
v_res_30_ = l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_checkPiUInvPBox(v_cert_29_);
v_r_31_ = lean_box(v_res_30_);
return v_r_31_;
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_PiUAnyBoxCert_ctorIdx(lean_object* v_x_32_){
_start:
{
if (lean_obj_tag(v_x_32_) == 0)
{
lean_object* v___x_33_; 
v___x_33_ = lean_unsigned_to_nat(0u);
return v___x_33_;
}
else
{
lean_object* v___x_34_; 
v___x_34_ = lean_unsigned_to_nat(1u);
return v___x_34_;
}
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_PiUAnyBoxCert_ctorIdx___boxed(lean_object* v_x_35_){
_start:
{
lean_object* v_res_36_; 
v_res_36_ = l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_PiUAnyBoxCert_ctorIdx(v_x_35_);
lean_dec_ref(v_x_35_);
return v_res_36_;
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_PiUAnyBoxCert_ctorElim___redArg(lean_object* v_t_37_, lean_object* v_k_38_){
_start:
{
lean_object* v_c_39_; lean_object* v___x_40_; 
v_c_39_ = lean_ctor_get(v_t_37_, 0);
lean_inc_ref(v_c_39_);
lean_dec_ref(v_t_37_);
v___x_40_ = lean_apply_1(v_k_38_, v_c_39_);
return v___x_40_;
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_PiUAnyBoxCert_ctorElim(lean_object* v_motive_41_, lean_object* v_ctorIdx_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_k_45_){
_start:
{
lean_object* v___x_46_; 
v___x_46_ = l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_PiUAnyBoxCert_ctorElim___redArg(v_t_43_, v_k_45_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_PiUAnyBoxCert_ctorElim___boxed(lean_object* v_motive_47_, lean_object* v_ctorIdx_48_, lean_object* v_t_49_, lean_object* v_h_50_, lean_object* v_k_51_){
_start:
{
lean_object* v_res_52_; 
v_res_52_ = l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_PiUAnyBoxCert_ctorElim(v_motive_47_, v_ctorIdx_48_, v_t_49_, v_h_50_, v_k_51_);
lean_dec(v_ctorIdx_48_);
return v_res_52_;
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_PiUAnyBoxCert_pi_elim___redArg(lean_object* v_t_53_, lean_object* v_pi_54_){
_start:
{
lean_object* v___x_55_; 
v___x_55_ = l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_PiUAnyBoxCert_ctorElim___redArg(v_t_53_, v_pi_54_);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_PiUAnyBoxCert_pi_elim(lean_object* v_motive_56_, lean_object* v_t_57_, lean_object* v_h_58_, lean_object* v_pi_59_){
_start:
{
lean_object* v___x_60_; 
v___x_60_ = l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_PiUAnyBoxCert_ctorElim___redArg(v_t_57_, v_pi_59_);
return v___x_60_;
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_PiUAnyBoxCert_invp_elim___redArg(lean_object* v_t_61_, lean_object* v_invp_62_){
_start:
{
lean_object* v___x_63_; 
v___x_63_ = l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_PiUAnyBoxCert_ctorElim___redArg(v_t_61_, v_invp_62_);
return v___x_63_;
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_PiUAnyBoxCert_invp_elim(lean_object* v_motive_64_, lean_object* v_t_65_, lean_object* v_h_66_, lean_object* v_invp_67_){
_start:
{
lean_object* v___x_68_; 
v___x_68_ = l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_PiUAnyBoxCert_ctorElim___redArg(v_t_65_, v_invp_67_);
return v___x_68_;
}
}
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_checkPiUAnyBox(lean_object* v_x_69_){
_start:
{
if (lean_obj_tag(v_x_69_) == 0)
{
lean_object* v_c_70_; uint8_t v___x_71_; 
v_c_70_ = lean_ctor_get(v_x_69_, 0);
lean_inc_ref(v_c_70_);
lean_dec_ref_known(v_x_69_, 1);
v___x_71_ = l_Smale6AllMasses_CaseIpB2_SheetWPi_checkPiUBox(v_c_70_);
return v___x_71_;
}
else
{
lean_object* v_c_72_; uint8_t v___x_73_; 
v_c_72_ = lean_ctor_get(v_x_69_, 0);
lean_inc_ref(v_c_72_);
lean_dec_ref_known(v_x_69_, 1);
v___x_73_ = l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_checkPiUInvPBox(v_c_72_);
return v___x_73_;
}
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_checkPiUAnyBox___boxed(lean_object* v_x_74_){
_start:
{
uint8_t v_res_75_; lean_object* v_r_76_; 
v_res_75_ = l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_checkPiUAnyBox(v_x_74_);
v_r_76_ = lean_box(v_res_75_);
return v_r_76_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00Smale6AllMasses_CaseIpB2_SheetWPiUInvP_checkPiUAnyBoxList_spec__0(lean_object* v_x_77_){
_start:
{
if (lean_obj_tag(v_x_77_) == 0)
{
uint8_t v___x_78_; 
v___x_78_ = 1;
return v___x_78_;
}
else
{
lean_object* v_head_79_; lean_object* v_tail_80_; uint8_t v___x_81_; 
v_head_79_ = lean_ctor_get(v_x_77_, 0);
lean_inc(v_head_79_);
v_tail_80_ = lean_ctor_get(v_x_77_, 1);
lean_inc(v_tail_80_);
lean_dec_ref_known(v_x_77_, 2);
v___x_81_ = l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_checkPiUAnyBox(v_head_79_);
if (v___x_81_ == 0)
{
lean_dec(v_tail_80_);
return v___x_81_;
}
else
{
v_x_77_ = v_tail_80_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00Smale6AllMasses_CaseIpB2_SheetWPiUInvP_checkPiUAnyBoxList_spec__0___boxed(lean_object* v_x_83_){
_start:
{
uint8_t v_res_84_; lean_object* v_r_85_; 
v_res_84_ = l_List_all___at___00Smale6AllMasses_CaseIpB2_SheetWPiUInvP_checkPiUAnyBoxList_spec__0(v_x_83_);
v_r_85_ = lean_box(v_res_84_);
return v_r_85_;
}
}
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_checkPiUAnyBoxList(lean_object* v_certs_86_){
_start:
{
uint8_t v___x_87_; 
v___x_87_ = l_List_all___at___00Smale6AllMasses_CaseIpB2_SheetWPiUInvP_checkPiUAnyBoxList_spec__0(v_certs_86_);
return v___x_87_;
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_checkPiUAnyBoxList___boxed(lean_object* v_certs_88_){
_start:
{
uint8_t v_res_89_; lean_object* v_r_90_; 
v_res_89_ = l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_checkPiUAnyBoxList(v_certs_88_);
v_r_90_ = lean_box(v_res_89_);
return v_r_90_;
}
}
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_okB7cInvPLeaf(lean_object* v_b_91_, lean_object* v_c_92_){
_start:
{
lean_object* v_a0_93_; lean_object* v_b0_94_; lean_object* v_a1_95_; lean_object* v_b1_96_; lean_object* v_a2_97_; lean_object* v_b2_98_; lean_object* v_a3_99_; lean_object* v_b3_100_; lean_object* v_base_101_; lean_object* v_pirm_102_; lean_object* v_piim_103_; lean_object* v_pirad_104_; uint8_t v___y_106_; lean_object* v_urm_108_; lean_object* v_urr_109_; lean_object* v_uim_110_; lean_object* v_uir_111_; uint8_t v___x_112_; 
v_a0_93_ = lean_ctor_get(v_b_91_, 0);
v_b0_94_ = lean_ctor_get(v_b_91_, 1);
v_a1_95_ = lean_ctor_get(v_b_91_, 2);
v_b1_96_ = lean_ctor_get(v_b_91_, 3);
v_a2_97_ = lean_ctor_get(v_b_91_, 4);
v_b2_98_ = lean_ctor_get(v_b_91_, 5);
v_a3_99_ = lean_ctor_get(v_b_91_, 6);
v_b3_100_ = lean_ctor_get(v_b_91_, 7);
v_base_101_ = lean_ctor_get(v_c_92_, 0);
lean_inc_ref(v_base_101_);
v_pirm_102_ = lean_ctor_get(v_c_92_, 1);
lean_inc(v_pirm_102_);
v_piim_103_ = lean_ctor_get(v_c_92_, 2);
lean_inc(v_piim_103_);
v_pirad_104_ = lean_ctor_get(v_c_92_, 3);
lean_inc(v_pirad_104_);
lean_dec_ref(v_c_92_);
v_urm_108_ = lean_ctor_get(v_base_101_, 0);
lean_inc(v_urm_108_);
v_urr_109_ = lean_ctor_get(v_base_101_, 1);
lean_inc(v_urr_109_);
v_uim_110_ = lean_ctor_get(v_base_101_, 2);
lean_inc(v_uim_110_);
v_uir_111_ = lean_ctor_get(v_base_101_, 3);
lean_inc(v_uir_111_);
lean_dec_ref(v_base_101_);
v___x_112_ = l_Smale6AllMasses_CaseIpB2_SheetWGlobalTree_inRealBiased(v_a0_93_, v_b0_94_, v_urm_108_, v_urr_109_);
if (v___x_112_ == 0)
{
lean_dec(v_uir_111_);
lean_dec(v_uim_110_);
v___y_106_ = v___x_112_;
goto v___jp_105_;
}
else
{
uint8_t v___x_113_; 
v___x_113_ = l_Smale6AllMasses_CaseIpB2_SheetWGlobalTree_inRealBiased(v_a1_95_, v_b1_96_, v_uim_110_, v_uir_111_);
v___y_106_ = v___x_113_;
goto v___jp_105_;
}
v___jp_105_:
{
if (v___y_106_ == 0)
{
lean_dec(v_pirad_104_);
lean_dec(v_piim_103_);
lean_dec(v_pirm_102_);
return v___y_106_;
}
else
{
uint8_t v___x_107_; 
v___x_107_ = l_Smale6AllMasses_CaseIpB2_SheetWGlobalTree_inDiskBiased(v_a2_97_, v_b2_98_, v_a3_99_, v_b3_100_, v_pirm_102_, v_piim_103_, v_pirad_104_);
return v___x_107_;
}
}
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_okB7cInvPLeaf___boxed(lean_object* v_b_114_, lean_object* v_c_115_){
_start:
{
uint8_t v_res_116_; lean_object* v_r_117_; 
v_res_116_ = l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_okB7cInvPLeaf(v_b_114_, v_c_115_);
lean_dec_ref(v_b_114_);
v_r_117_ = lean_box(v_res_116_);
return v_r_117_;
}
}
LEAN_EXPORT uint8_t l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_okB7cAnyLeaf(lean_object* v_b_118_, lean_object* v_x_119_){
_start:
{
if (lean_obj_tag(v_x_119_) == 0)
{
lean_object* v_c_120_; uint8_t v___x_121_; 
v_c_120_ = lean_ctor_get(v_x_119_, 0);
lean_inc_ref(v_c_120_);
lean_dec_ref_known(v_x_119_, 1);
v___x_121_ = l_Smale6AllMasses_CaseIpB2_SheetWGlobalTree_okB7cLeaf(v_b_118_, v_c_120_);
return v___x_121_;
}
else
{
lean_object* v_c_122_; uint8_t v___x_123_; 
v_c_122_ = lean_ctor_get(v_x_119_, 0);
lean_inc_ref(v_c_122_);
lean_dec_ref_known(v_x_119_, 1);
v___x_123_ = l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_okB7cInvPLeaf(v_b_118_, v_c_122_);
return v___x_123_;
}
}
}
LEAN_EXPORT lean_object* l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_okB7cAnyLeaf___boxed(lean_object* v_b_124_, lean_object* v_x_125_){
_start:
{
uint8_t v_res_126_; lean_object* v_r_127_; 
v_res_126_ = l_Smale6AllMasses_CaseIpB2_SheetWPiUInvP_okB7cAnyLeaf(v_b_124_, v_x_125_);
lean_dec_ref(v_b_124_);
v_r_127_ = lean_box(v_res_126_);
return v_r_127_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_CaseIpB2SheetWGlobalTree__v1(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_CaseIpB2SheetWPiUInvP__v1(uint8_t builtin) {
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
res = initialize_CaseIpB2SheetWGlobalTree__v1(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
