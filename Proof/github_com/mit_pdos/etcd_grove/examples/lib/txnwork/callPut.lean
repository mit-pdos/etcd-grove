/-
Lean-first (no Rocq counterpart).

The proof of `callPut`: `cli.Put` is `(*kv).Put` through the client's `KV` field (`ptr_Put_unfold`), by
`kv.Put.spec` at `putOpts(ign)`'s options; then the output: on success the reply's header revision, the
model's (`mrunL_putIn`, the put not refused at the state the update fired at); on an error, `failOf`'s:
at key-not-found's, the refusal linearized at a state where the server refuses the put (`kv.Put.spec`'s
refusal arm through `refusalOut_keyNotFound`), never duplicate-key's or too-many-operations' (the arm
excludes their descriptions), else an unknown outcome.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.callPut
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.putOpts
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.failOf
public import Spec.go_etcd_io.etcd.client.v3.kv__Put
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.OpTree
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Proof.go_etcd_io.etcd.client.v3.KVMembers
public import Perennial.Proof.context.Link

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- `kv.Put.spec`'s refusal arm at the description `d`. -/
def putArm (Q : KVState → IProp GF) (key val : GoString) (ign : w64) (d : GoString) : IProp GF :=
  iprop(⌜d ≠ go_etcd_io.etcd.cache.v3.dupKeyDesc ∧ d ≠ go_etcd_io.etcd.cache.v3.tooManyOpsDesc⌝ ∗
    (⌜d = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ -∗
      ∃ σ : KVState, Q σ ∗ ⌜putRefusedAt (putWireOf (opPutModel key val (putOptsM ign))) σ⌝))

set_option maxHeartbeats 800000 in
theorem callPut.wp_proof (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_putOpts : putOpts.spec (GF := GF) (hG := hG))
    (wp_Put : kv.Put.spec (GF := GF) (hG := hG))
    (wp_failOf : failOf.spec (GF := GF) (hG := hG)) :
    callPut.spec (GF := GF) (hG := hG) := by
  intro cl api γ key val ign Q hAs hign hsz
  wp_start as ⟨Hlt, #Hkc, Hau⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  iunfold kvCli at Hkc
  icases Hkc with ⟨#Hkvf, #Hkv⟩
  wp_auto
  wp_apply context.wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %cctx %ccd %ccancel ⟨#Hccancel, #Hcctx, #Hcce, -⟩
  (try wp_auto)
  wp_apply wp_putOpts ign as %sl #Hopts
  · iframe #
  (try wp_auto)
  rw [go_etcd_io.etcd.client.v3.Client.TypeAssumptions.ptr_Put_unfold.method_unfold]
  wp_pures
  wp_auto
  ihave #HkvW := client.isKv_W api γ none false $$ Hkv
  wp_apply (wp_Put api γ none false cctx ccd key val sl (putOptsM ign) Q) $$ [Hlt Hau]
    as %resp %err ⟨Hlt, Hout⟩
  · iframe Hlt
    iframe #
    isplitl []
    · ipureintro
      refine ⟨putOptsM_ok key val ign, putModel_t key val ign, ?_, KVOp.inWO_none _⟩
      rw [putWireOf_putOpts]; rfl
    isplitl [Hau]
    · iexact Hau
    ipureintro; exact hsz
  (try wp_auto)
  wp_apply Hccancel
  ihave #Hrpc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  ihave #Hri : (go_etcd_io.etcd.cache.v3.rpctypesInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hrpc
  icases Hout with (⟨%Herr, %m, %σ, #Hm, HQ, %Hσ, -⟩ | ⟨%Herr, #Hke, Hd⟩)
  · subst Herr
    iunfold putRespMsg at Hm
    icases Hm with ⟨%Hnn, %h, %pk, #Hh, #Hhf, -⟩
    iunfold hdrFull at Hhf
    icases Hhf with ⟨%Hhn, -, -, #Hrevf, -, -⟩
    wp_auto
    iapply HΦ
    iframe Hlt
    iright
    iexists σ
    iframe HQ
    rw [mrunL_putIn σ key val ign hign, if_neg Hσ.2.2.2.2.2]
    iapply outOwn_mk_none _ _ rfl rfl rfl rfl ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
    exact Hσ.1
  · obtain ⟨Hne, Hnull⟩ := Herr
    ispecialize Hd $$ %trivial
    iunfold kvErr at Hke
    icases Hke with ⟨%hce, -, -⟩
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
      wp_auto
      wp_apply (wp_failOf (GoInterface.ok ei) (etcdErrTyped_of_clientErr _ hce)) as %y Hy
      iapply HΦ
      iframe Hlt
      ihave Hd : iprop(∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs (GoInterface.ok ei) d ∗
          putArm Q key val ign d) $$ [Hd]
      · unfold putArm; iexact Hd
      icases Hy with (⟨Hy, #HK⟩ | ⟨Hy, #HK⟩ | ⟨Hy, #HK⟩ | Hy)
      · iright
        ihave R := refusalOut_keyNotFound (GoInterface.ok ei) (putArm Q key val ign) $$ Hri HK Hd
        iunfold putArm at R
        icases R with ⟨-, R⟩
        ihave ⟨%σ, HQ, %Hr⟩ := R $$ %rfl
        iexists σ
        iframe HQ
        rw [mrunL_putIn σ key val ign hign, if_pos Hr]
        iexact Hy
      · ihave R := refusalOut_dupKey (GoInterface.ok ei) (putArm Q key val ign) $$ Hri HK Hd
        iunfold putArm at R
        icases R with ⟨%Hc, -⟩
        exact absurd rfl Hc.1
      · ihave R := refusalOut_tooManyOps (GoInterface.ok ei) (putArm Q key val ign) $$ Hri HK Hd
        iunfold putArm at R
        icases R with ⟨%Hc, -⟩
        exact absurd rfl Hc.2
      · ileft
        iexact Hy

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
