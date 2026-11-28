/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/concurrentReadTx__RUnlock.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.concurrentReadTx__RUnlock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.sharedBoltTx__finishWait
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.ReadLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

theorem backend.concurrentReadTx.RUnlock.wp_proof
    (hfw : backend.sharedBoltTx.finishWait.spec (GF := GF) (hG := hG)) :
    backend.concurrentReadTx.RUnlock.spec (GF := GF) (hG := hG) := by
  intro γ P W Pk b crt rtx rv
  wp_start as H
  unfold crtSnap
  icases H with ⟨%m, %Pb, %cm, %tm, %wg, %γw, %γo, %γt, %k, %q, %rt, %cst, #Hrt, #Htm, -, -, -,
    #Hrst, #Hwg, Hown, #Hg, Hsh, #Hintv, #Hwgi, %Hwf⟩
  icases Hrst with ⟨#Hrst, #Htmc⟩
  wp_auto
  wp_apply (hfw γ cst DFrac.discard rtx rv.1 wg γw γo γt k q) $$ [$Hwg $Hwgi $Hsh] as ⟨-, Htok⟩
  iapply HΦ
  unfold crTok
  iexists rt, tm
  iframe; iframe #


end proof

end EtcdGrove
end Perennial
