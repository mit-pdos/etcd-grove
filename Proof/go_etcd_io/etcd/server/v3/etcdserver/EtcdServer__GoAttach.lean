/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__GoAttach.lean`. Lean-first (no
Rocq counterpart); see `InvGoAttach.lean`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__GoAttach
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__attach
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_uber_org.zap.Logger__Warn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem EtcdServer.GoAttach.wp_proof
    (hA : EtcdServer.attach.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hW : zap.Logger.Warn.spec (GF := GF) (hG := hG)) :
    EtcdServer.GoAttach.spec (GF := GF) (hG := hG) := by
  intro s γ f P
  wp_start as ⟨Hwr, Htok, HP, Hf⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hok : srvGoAttachOk s γ $$ [Hwr]
  · iunfold srvWgReaderAt at Hwr; icases Hwr with ⟨#Hok, -⟩; iexact Hok
  iunfold srvGoAttachOk at Hok
  icases Hok with ⟨%ch, %c, #Hch, #Hint, #Hwg, #Hinv, #Hguard, #Hctx, ⟨%l, #Hlg, #Hlgnn⟩, #HrP, %Hbound⟩
  wp_auto
  have hA' := hA s γ false
  simp only [goEntryLevel, goEntry, Bool.false_eq_true, ↓reduceIte] at hA'
  wp_apply hA' $$ [$Hwr $Htok] as %b ⟨Hwr, Hb⟩
  cases b
  · -- the server is stopping: `f` is dropped
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hb with ⟨-, Htok⟩
    wp_auto_lc 1
    imod raftPool_borrowL (srvLgReader s) ⊤ (fun _ _ => CoPset.mem_full) $$ [Hlc1 HrP Htok]
      with ⟨Hlr, Hloan⟩
    · iframe Hlc1 HrP; iexact Htok
    wp_apply hLg s l $$ [$Hlr] as ⟨#Hl, Hlr⟩
    · iframe #
    (try wp_auto)
    wp_apply +noauto hW l _ _ $$ []
    · iframe #
    imod raftLoanL_giveBack (srvLgReader s) ⊤ (fun _ _ => CoPset.mem_full) $$ [Hloan Hlr]
      with Htok
    · iframe Hloan Hlr
    (try wp_auto)
    iapply HΦ
    iframe Hwr Htok
  · simp only [↓reduceIte]
    wp_auto
    wp_apply wp_fork_tok_upd
    iintro Htt -
    imod goAttach_fork γ $$ [Hb Htt] with ⟨Htok, Hrun, Hfrom⟩
    · iframe Hinv Htt; iexact Hb
    imodintro
    isplitl [Hrun Hfrom HP Hf s f]
    · (try wp_auto)
      wp_apply wp_with_defer as %defer' defer'
      (try wp_auto)
      wp_bind (App (Val #f) (Val #()))
      iapply Hf $$ [HP Hrun Hfrom]
      · iframe HP Hrun Hfrom
      inext
      iintro ⟨Hrun, Hfrom⟩
      (try wp_auto)
      wp_apply wp_goAttach_Done s γ $$ [$Hsync $Hwg $Hinv $Hrun] as H0
      (try wp_auto)
      iapply (threadTok_level0 (GF := GF)).2
      iframe H0 Hfrom
    (try wp_auto)
    iapply HΦ
    iframe Hwr Htok

end proof

end EtcdGrove
end Perennial
