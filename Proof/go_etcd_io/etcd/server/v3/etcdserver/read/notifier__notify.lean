/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/read/notifier__notify.lean`. Lean-first (no Rocq
counterpart); the request path's unit 4a.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.read.notifier__notify

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.read

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.read.Assumptions]

theorem read.notifier.notify.wp_proof : read.notifier.notify.spec (GF := GF) (hG := hG) := by
  intro nc γn γr err rid
  wp_start as ⟨Hown, #Herr, #HrE, Hfz⟩
  iunfold notifierOwn at Hown
  icases Hown with ⟨%ch, %γ, %e, %rid0, #Hc, Hbc, He, Hr⟩
  wp_auto
  ipersist He
  ipersist Hr
  ihave #HQ : notified nc γn γr $$ [Hfz]
  · iunfold notified
    iexists err
    iframe He Herr HrE
    isplitl [Hfz]
    · cases err with
      | ok ei => ileft; ipureintro; intro h; cases h
      | nil => iright; iapply Hfz; ipureintro; rfl
    · iexists rid; iexact Hr
  wp_apply wp_broadcast_chan_close ch γ (notified nc γn γr) $$ [Hbc] as -
  · iframe Hbc HQ
  wp_end

end proof

end EtcdGrove
end Perennial
