/-
Proof of `Spec/go_etcd_io/etcd/client/v3/concurrency/NewMutex.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.concurrency.NewMutex

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace concurrency

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.concurrency

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

theorem NewMutex.wp_proof_at (C : Loc → GoString → IProp GF) [∀ cl pfx, Persistent (C cl pfx)] : NewMutex.specAt (GF := GF) (hG := hG) C := by
  intro s γ client id pfx
  wp_start as ⟨#Hs, #Hc, %Hpl⟩
  iapply wp_fupd
  wp_auto
  irename «$r0» => Hm
  generalize «$r0_ptr» = m at *
  iStructNamed Hm
  ipersist s
  ipersist pfx
  imodintro
  iapply HΦ
  unfold isMutex mutexState MutexSt.init
  iframe
  iframe #
  ipureintro
  simp; word
theorem NewMutex.wp_proof : NewMutex.spec (GF := GF) (hG := hG) :=
  NewMutex.wp_proof_at isEtcdMutexClient

end proof

end concurrency
end EtcdGrove
end Perennial
