/-
The proof of `Spec/github_com/mit_pdos/etcd_grove/examples/k8s/compactor/NewShared.lean`. Lean-first.

`StartCompactorPerEndpoint`'s contracts from the share (`casOk_of_cinvD`, `keyReadOk_of_cinvD`, at
`Seen := seenOkD γ`, `recorded := True`) and the endpoints' claims, as `apiserver`'s shared arm.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.NewShared
public import Spec.k8s_io.apiserver.pkg.storage.etcd3.StartCompactorPerEndpoint
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_compactor

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver k8s

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [sync_sem : sync.Assumptions]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Assumptions]

theorem NewShared.wp_proof
    (wp_StartCompactorPerEndpoint : k8s.StartCompactorPerEndpoint.spec (GF := GF) (hG := hG)) :
    NewShared.spec (GF := GF) (hG := hG) := by
  intro _ cl K γk γ hsame hcmp hcret
  wp_start as ⟨Hlt, #HK, #Hko, #Hwo, #Hsh, #Heps⟩
  ihave #Pe3 : isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3 $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Hcas := k8s_dist.casOk_of_cinvD K.kvs γk hsame γ $$ Hsh
  ihave #Hkr := k8s_dist.keyReadOk_of_cinvD γk γ $$ Hsh
  wp_auto
  wp_apply (wp_StartCompactorPerEndpoint cl K γk (k8s_dist.seenOkD γ) (fun _ => iprop(True)) _ hsame
      hcmp hcret (by decide)) $$ [$Hlt] as %c ⟨Hlt, %cl', %γc, #Hc, #H0⟩
  · iframe #
  (try wp_auto)
  iapply HΦ
  iframe Hlt
  iexists cl', γc
  iframe #

end proof

end k8s_compactor
end EtcdGrove
end Perennial
