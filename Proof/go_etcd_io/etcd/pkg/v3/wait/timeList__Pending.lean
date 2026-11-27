/-
Proof of `Spec/go_etcd_io/etcd/pkg/v3/wait/timeList__Pending.lean` (etcd-io/etcd#22495). Lean-first
(no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.wait.timeList__Pending

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.wait.Assumptions]

theorem wait.timeList.Pending.wp_proof : wait.timeList.Pending.spec (GF := GF) (hG := hG) := by
  intro tl P
  wp_start as #Htl
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold isTimeList at Htl
  icases Htl with ⟨%mref, #Hm, #Hmu, #Hmono, #Hcl, %Hrb⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, HR⟩
  iunfold timeListR at HR
  icases HR with ⟨%last, %M, %sl, %xs, Hlast, HM, #Hlastp, Hh, Hho, Hrc, %Hxs, Hchs⟩
  (try wp_auto)
  wp_apply (wp_map_len (K := w64) (V := Loc) mref M (DFrac.own 1)) $$ [HM] as HM
  · iexact HM
  (try wp_auto)
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hlast HM Hh Hho Hrc Hchs]
  · inext; iunfold timeListR; iexists last, M, sl, xs; iframe; iframe #; ipureintro; exact Hxs
  (try wp_auto)
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
