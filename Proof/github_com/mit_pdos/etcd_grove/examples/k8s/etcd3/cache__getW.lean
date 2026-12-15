module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.cache__getW
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj item mstore mcfg state)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

theorem cache.getW.wp_proof :
    cache.getW.spec (GF := GF) (hG := hG) := by
  intro c tbl B id
  wp_start as #Hc
  ihave #Psync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold isCacheB at Hc
  icases Hc with ⟨#Hc, -, -⟩
  (try wp_auto)
  icases Hc with ⟨%γHc, #Hc⟩
  wp_apply (sync.Mutex.wp_Lock _ _ (cacheInv c tbl B)) $$ [$Hc] as ⟨Hlocked, HR⟩
  iunfold cacheInv at HR
  icases HR with ⟨%mp, %m, %mpw, %mw, Hobjs, Hm, #Hall, Hw, Hwm, %Hb⟩
  (try wp_auto)
  wp_apply wp_map_lookup2 $$ Hwm as Hwm
  (try wp_auto)
  wp_apply (sync.Mutex.wp_Unlock _ _ (cacheInv c tbl B)) $$ [Hlocked Hobjs Hm Hw Hwm]
  · iframe #
    iframe Hlocked
    inext
    iunfold cacheInv
    iexists mp, m, mpw, mw
    iframe
    iframe #
    ipureintro; exact Hb
  (try wp_auto)
  iapply HΦ
  ipureintro
  intro hok
  cases h : mw !! id with
  | none => simp [h] at hok
  | some ob => simp only [h, Option.getD_some]; exact Hb.2 id ob h

end proof

end k8s_etcd3
end EtcdGrove
end Perennial
