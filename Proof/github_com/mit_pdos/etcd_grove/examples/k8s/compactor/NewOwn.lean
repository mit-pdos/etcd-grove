/-
The proof of `Spec/github_com/mit_pdos/etcd_grove/examples/k8s/compactor/NewOwn.lean`. Lean-first.

`NewCompactor`'s contracts from the share (`casOk_of_cinvD`, `keyReadOk_of_cinvD`, at `Seen := seenOkD γ`,
`recorded := True`), no `onClose` (`closeOk_nil`), as `apiserver`'s own arm.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.NewOwn
public import Spec.k8s_io.apiserver.pkg.storage.etcd3.NewCompactor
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
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Assumptions]

theorem NewOwn.wp_proof
    (wp_NewCompactor : k8s.NewCompactor.spec (GF := GF) (hG := hG)) :
    NewOwn.spec (GF := GF) (hG := hG) := by
  intro _ cl K γk γ hsame hcmp hcret
  wp_start as ⟨#HK, #Hko, #Hwo, #Hsh⟩
  ihave #Pe3 : isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3 $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Hcas := k8s_dist.casOk_of_cinvD K.kvs γk hsame γ $$ Hsh
  ihave #Hkr := k8s_dist.keyReadOk_of_cinvD γk γ $$ Hsh
  wp_auto
  wp_apply (wp_NewCompactor cl K γk (k8s_dist.seenOkD γ) (fun _ => iprop(True)) _ _ _ hsame hcmp hcret
      (by decide)) $$ [] as %c %γc ⟨#Hc, #H0⟩
  · iframe #
    iapply k8s.closeOk_nil
  (try wp_auto)
  iapply HΦ
  iframe #

end proof

end k8s_compactor
end EtcdGrove
end Perennial
