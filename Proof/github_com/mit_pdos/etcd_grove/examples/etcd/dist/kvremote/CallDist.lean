/-
Lean-first (no Rocq counterpart).

The proof of `Call_dist.spec` (txnwork's `Call` across machines): txnwork's `Call.spec` at the view's
client. The view's client facts `kvClientAt cl api eps V Γ` give txnwork's `kvCli cl api Γ.kv` (its `KV`
field's points-to, and `isKv` of the auth-off view, `isKv_of_kvClientAt`); `sortNamesOk` comes from the
packages' facts (`sortNamesOk_of_init`). (Until 2026-12-06 this file held copies of txnlin's call proofs
over the client calls' cross-machine laws, `ClientCallDistLaws.lean`.)
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.CallDist
public import Proof.go_etcd_io.etcd.client.v3.SortNamesInit

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open EtcdGrove.etcd_dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem Call_dist.wp_proof (wp_Call : Call.spec (GF := GF) (hG := hG)) :
    Call_dist.spec (GF := GF) (hG := hG) := by
  intro _ π cl api eps V Γ x m Q hauth hAs hgen
  iintro %Φ ⟨#Ptxw, #Pcli, Hlt, Hx, #Hkc, Hupd⟩ HΦ
  ihave #Hkv := isKv_of_kvClientAt cl api eps V Γ hauth $$ Hkc
  ihave #Hkf : iprop(clientF cl go!"KV" ↦□
      interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty) #api) $$ [Hkc]
  · iunfold kvClientAt at Hkc
    icases Hkc with ⟨-, -, #Hkf, -⟩
    iexact Hkf
  ihave #Hsn : sortNamesOk (GF := GF) $$ []
  · iapply sortNamesOk_of_init hAs
    isplitl [] <;> iPkgInit
  iapply (wp_Call cl api Γ.kv x m Q hAs hgen) $$ [Hlt Hx Hupd] HΦ
  iframe Ptxw Pcli Hlt Hx Hupd Hsn
  unfold kvCli
  iframe Hkf Hkv

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
