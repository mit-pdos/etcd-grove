/-
Proof of `Spec/google_golang_org/grpc/WithInsecure.lean` over the model's body (`models/grpc`, which
keeps grpc-go v1.84.0's `WithInsecure`): its closure sets `copts.TransportCredentials` to
`insecure.NewCredentials()`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.google_golang_org.grpc.WithInsecure
public import Spec.google_golang_org.grpc.credentials.insecure.NewCredentials

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

set_option goose.wp.extras true in
theorem grpc.WithInsecure.wp_proof
    (wp_NewCredentials : insecure.NewCredentials.spec (GF := GF) (hG := hG)) :
    grpc.WithInsecure.spec (GF := GF) (hG := hG) := by
  wp_start
  ihave #Hins : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.credentials.insecure $$ []
  · iPkgInit
  iapply wp_fupd
  wp_auto
  wp_func_lits
  wp_func_call
  wp_call
  wp_auto
  ipersist «$r0»
  imodintro
  iapply HΦ
  unfold grpcDialOptIs dialOptFnOk
  iexists _, _
  isplitr
  · ipureintro; rfl
  isplitr
  · iexact «$r0»
  imodintro
  iintro %p %dopt %Ψ Hp HΨ
  wp_auto
  wp_apply wp_NewCredentials $$ [$Hins] as %ic %Hic
  try wp_auto
  iapply HΨ $$ Hp
  ipureintro
  simp [dialOptsKeep, dialOptsFrom, dialOptSets, Hic]

end proof

end EtcdGrove
end Perennial
