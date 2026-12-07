/- Lean-first (no Rocq counterpart). The proof of `checkCacheLin` (`Spec/.../dist/client/checkCacheLin.lean`):
`txnwork.Model()`'s `isModel` (`isModel_of_step`), then porcupine's `CheckOperationsVerbose` at a timeout of `0`,
whose verdict on a linearizable history is `Ok` (`checkResult_complete`). -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.checkCacheLin
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Model
public import Spec.github_com.anishathalye.porcupine.CheckOperationsVerbose
public import Proof.github_com.anishathalye.porcupine.Soundness
public import Perennial.Proof.context.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdGrove.etcd_txnlin
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

theorem checkCacheLin.wp_proof (wp_Model : Model.spec (GF := GF) (hG := hG))
    (wp_COV : porcupine.CheckOperationsVerbose.spec (GF := GF) (hG := hG)) :
    checkCacheLin.spec (GF := GF) (hG := hG) := by
  intro osl hs L hh hlin
  wp_start as ⟨#Hops, #Hio⟩
  ihave #Hcc : _root_.Perennial.context.isClosedchanInit (GF := GF) $$ []
  · iapply _root_.Perennial.context.isClosedchanInit_of_init
    iPkgInit
  ihave #Ptw : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork $$ []
  · iPkgInit
  ihave #Ppc : isPkgInit (PROP := IProp GF) pkg_id.github_com.anishathalye.porcupine $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_Model as %m ⟨%Hp, #Hmod⟩
  icases Hmod $$ %L with ⟨#Hi, #Hs, #Heh⟩
  ihave #Hm : isModel (linkvtxnS (GF := GF) L) m $$ []
  · iapply isModel_of_step
    iframe Hi Hs Heh
    ipureintro; exact ⟨Hp.1, Hp.2.1, Hp.2.2⟩
  wp_apply wp_COV _ (linkvtxnS (GF := GF) L) m osl hs DFrac.discard (W64 0) as %r %info ⟨%Hr, -⟩
  · iframe #; ipureintro; exact hh
  have hok : r = go!"Ok" := by
    rcases checkResult_complete Hr hlin with h | ⟨-, h⟩
    · exact h
    · exact absurd h (by decide)
  subst hok
  (try wp_auto)
  iapply HΦ
  ipureintro
  rfl

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
