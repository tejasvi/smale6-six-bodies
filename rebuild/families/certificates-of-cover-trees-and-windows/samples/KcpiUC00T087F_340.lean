/- certificates of the tree KcpiUC00T087F, file 340: the boxes c2720 to c2727 with 38 leaves,
   each with its tree of cases and the smaller boxes that are left over. -/
import NSMDispWtV5F_v1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Smale6AllMasses.CaseIpB2.NSO2.Cert.KcpiUC00T087F

open Smale6AllMasses.CaseIpB2.NSO2.Tree
open Smale6AllMasses.CaseIpB2.NSO2.P3H2Q.DispMWtV5F

def box_c2720 : Box := (Box.mk 0 549755813888 163208757248 171798691840 755610111452 809582262270 (-137452697368) (-130580062500) (-13745269737) (-6872634869))
def tree_c2720 : NSTree := (.split 2 .ext (.split 3 (.split 4 (.kill 67108863 .done) (.kill 67108863 .done)) (.split 4 (.kill 67108863 .done) (.kill 67108863 .done))))
theorem cert_c2720 : treeCheckF 0 box_c2720 16777215 tree_c2720 = (true, [((Box.mk 0 549755813888 163208757248 171798691840 755610111452 782596186861 (-137452697368) (-130580062500) (-13745269737) (-6872634869)), 16777215)]) := by decide +kernel

def box_c2721 : Box := (Box.mk 0 549755813888 163208757248 171798691840 809582262270 863554413089 (-137452697368) (-130580062500) (-13745269737) (-6872634869))
def tree_c2721 : NSTree := (.split 2 (.split 3 (.split 4 (.kill 67108863 .done) (.kill 50331647 .done)) (.split 4 (.kill 67108863 .done) (.kill 67108863 .done))) (.split 3 (.split 4 (.kill 50331647 .done) (.kill 50331647 .done)) (.split 4 (.kill 67108863 .done) (.kill 67108863 .done))))
theorem cert_c2721 : treeCheckF 0 box_c2721 16777215 tree_c2721 = (true, []) := by decide +kernel

def box_c2722 : Box := (Box.mk 0 549755813888 154618822656 171798691840 755610111452 809582262270 (-137452697368) (-130580062500) (-6872634869) (-3436317435))
def tree_c2722 : NSTree := (.split 1 (.split 2 (.split 3 (.kill 50331647 .done) (.kill 50331647 .done)) (.kill 50331647 .done)) (.split 2 (.split 3 (.kill 67108863 .done) (.kill 67108863 .done)) (.split 3 (.kill 50331647 .done) (.kill 67108863 .done))))
theorem cert_c2722 : treeCheckF 0 box_c2722 16777215 tree_c2722 = (true, []) := by decide +kernel

def box_c2723 : Box := (Box.mk 0 549755813888 154618822656 171798691840 809582262270 863554413089 (-137452697368) (-130580062500) (-6872634869) (-3436317435))
def tree_c2723 : NSTree := (.split 2 (.split 1 (.kill 50331647 .done) (.split 3 (.kill 50331647 .done) (.kill 67108863 .done))) (.split 1 (.kill 50331647 .done) (.split 3 (.kill 50331647 .done) (.kill 50331647 .done))))
theorem cert_c2723 : treeCheckF 0 box_c2723 16777215 tree_c2723 = (true, []) := by decide +kernel

def box_c2724 : Box := (Box.mk 0 549755813888 154618822656 163208757248 755610111452 863554413089 (-130580062500) (-127143745066) (-13745269737) (-6872634869))
def tree_c2724 : NSTree := (.split 2 .ext .ext)
theorem cert_c2724 : treeCheckF 0 box_c2724 16777215 tree_c2724 = (true, [((Box.mk 0 549755813888 154618822656 163208757248 755610111452 809582262270 (-130580062500) (-127143745066) (-13745269737) (-6872634869)), 16777215), ((Box.mk 0 549755813888 154618822656 163208757248 809582262270 863554413089 (-130580062500) (-127143745066) (-13745269737) (-6872634869)), 16777215)]) := by decide +kernel

def box_c2725 : Box := (Box.mk 0 549755813888 154618822656 163208757248 755610111452 863554413089 (-127143745066) (-123707427631) (-13745269737) (-6872634869))
def tree_c2725 : NSTree := (.split 2 .ext .ext)
theorem cert_c2725 : treeCheckF 0 box_c2725 16777215 tree_c2725 = (true, [((Box.mk 0 549755813888 154618822656 163208757248 755610111452 809582262270 (-127143745066) (-123707427631) (-13745269737) (-6872634869)), 16777215), ((Box.mk 0 549755813888 154618822656 163208757248 809582262270 863554413089 (-127143745066) (-123707427631) (-13745269737) (-6872634869)), 16777215)]) := by decide +kernel

def box_c2726 : Box := (Box.mk 0 549755813888 163208757248 171798691840 755610111452 809582262270 (-130580062500) (-123707427631) (-13745269737) (-6872634869))
def tree_c2726 : NSTree := (.split 3 .ext .ext)
theorem cert_c2726 : treeCheckF 0 box_c2726 16777215 tree_c2726 = (true, [((Box.mk 0 549755813888 163208757248 171798691840 755610111452 809582262270 (-130580062500) (-127143745066) (-13745269737) (-6872634869)), 16777215), ((Box.mk 0 549755813888 163208757248 171798691840 755610111452 809582262270 (-127143745066) (-123707427631) (-13745269737) (-6872634869)), 16777215)]) := by decide +kernel

def box_c2727 : Box := (Box.mk 0 549755813888 154618822656 171798691840 755610111452 809582262270 (-130580062500) (-127143745066) (-6872634869) 0)
def tree_c2727 : NSTree := (.split 4 (.split 1 (.split 2 (.kill 67108863 .done) (.kill 67108863 .done)) (.kill 67108863 .done)) (.split 1 (.split 2 (.kill 67108863 .done) (.kill 50331647 .done)) (.kill 67108863 .done)))
theorem cert_c2727 : treeCheckF 0 box_c2727 16777215 tree_c2727 = (true, []) := by decide +kernel

end Smale6AllMasses.CaseIpB2.NSO2.Cert.KcpiUC00T087F
