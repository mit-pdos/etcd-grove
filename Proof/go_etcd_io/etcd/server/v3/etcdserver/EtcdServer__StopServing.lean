/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__StopServing.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__StopServing
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__attach

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem EtcdServer.StopServing.wp_proof
    (hA : EtcdServer.attach.spec (GF := GF) (hG := hG)) :
    EtcdServer.StopServing.spec (GF := GF) (hG := hG) := by
  intro s γ f P
  wp_start as ⟨Hwr, Htok, HP, #Hf⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hok : srvGoAttachOk s γ $$ [Hwr]
  · iunfold srvWgReaderAt at Hwr; icases Hwr with ⟨#Hok, -⟩; iexact Hok
  iunfold srvGoAttachOk at Hok
  icases Hok with ⟨%ch, %c, #Hch, #Hint, #Hwg, #Hinv, -⟩
  ihave #His_ch : isChan ch γ.ch Unit $$ []
  · iunfold isStopChanInternal at Hint; icases Hint with ⟨$, -⟩
  wp_auto
  have hA' := hA s γ true
  simp only [goEntryLevel, goEntry, ↓reduceIte] at hA'
  wp_apply hA' $$ [$Hwr $Htok] as %b ⟨Hwr, Hb⟩
  cases b
  · -- the server is stopping: `f` in the caller
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hb with ⟨#Hst, Htok⟩
    wp_auto
    wp_apply Hf $$ [$HP $Hst]
    (try wp_auto)
    iapply HΦ
    iframe Hwr Htok
  · simp only [↓reduceIte]
    wp_auto
    wp_apply wp_fork_tok_upd
    iintro Htt -
    imod goAttached_fork γ $$ [$Hinv $Hb $Htt] with ⟨Htok, Hrun, Hfrom⟩
    imodintro
    isplitl [Hrun Hfrom HP f s]
    · (try wp_auto)
      wp_apply wp_with_defer as %defer defer
      (try wp_auto)
      wp_apply chan.wp_receive ch γ.ch $$ [] [-]
      · iexact His_ch
      iintro -
      iapply stop_chan_receive_at ch γ.ch γ.chi iprop(True) _ $$ Hint
      iintro ⟨-, #Hd⟩
      wp_auto_lc 1
      iapply fupd_wp
      imod goStopped_of_closed γ $$ [] with Hst
      · iframe Hinv Hd
      imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 Hst with #Hst
      imodintro
      wp_apply Hf $$ [$HP $Hst]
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
